"""Replay the supplied kernel export without building mathlib. Python 3.10+."""
from pathlib import Path
import argparse, gzip, json, re, shutil, subprocess, tempfile
from verify import ROOT, ALLOWED, exports, require, sha, declarations

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--checker",type=Path,required=True,help="path to Lean 3.51.1 leanchecker")
    args=p.parse_args()
    evidence=ROOT/"evidence"
    report=json.loads((evidence/"report.json").read_text(encoding="utf8"))
    files=sorted((ROOT/"src").glob("*.lean"))
    require({f.name:sha(f) for f in files}==report["sources"],"source hash mismatch")
    names=declarations(files)
    require(names==report["index"],"source index differs from recorded index")
    with tempfile.TemporaryDirectory(prefix="srap_replay_") as temp:
        out=Path(temp)/"theorems.export"
        with gzip.open(evidence/"theorems.export.gz","rb") as source, out.open("wb") as f:
            shutil.copyfileobj(source,f)
        require(sha(out)==report["export_sha256"],"export hash mismatch")
        require(exports(out,names)==report["exported_axioms"],"exported axioms mismatch")
        print("Checked all source hashes and proof export for",len(names),"theorems.",flush=True)
        result=subprocess.run([str(args.checker.resolve()),str(out)],capture_output=True,cwd=temp)
        log=(result.stdout+result.stderr).decode("utf8",errors="replace").strip()
        require(result.returncode==0 and re.search(r"checked (\d+) declarations",log) is not None,log)
        n=int(re.search(r"checked (\d+) declarations",log)[1])
        require(n==report["kernel_declarations_including_dependencies"],"checker count changed")
        print("PASS",log,flush=True)
if __name__=="__main__":main()
