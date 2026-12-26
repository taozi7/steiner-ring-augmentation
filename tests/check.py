"""Replay Lean 3, Z3 and the finite SRAP checks. Run without -O."""
import argparse
from hashlib import sha256
from pathlib import Path
from importlib.metadata import version, PackageNotFoundError
import json
import os
import platform
import re
import subprocess

if not __debug__:
    raise SystemExit("Python assertions are required. Run without -O and unset PYTHONOPTIMIZE.")

import formal
import initial
import normalize
import thin_oracle
import tight

HOME = Path(__file__).resolve().parent


def record(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")


def type_check(lean):
    src = HOME.parent / "src" / "PaperCore.lean"
    code = src.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|axioms?\.sorry|constant|unsafe)\b", code):
        raise ValueError("Prohibited proof placeholder or declaration found.")
    def invoke(*args):
        result = subprocess.run([lean, *args], capture_output=True, encoding="utf-8",
                                errors="replace")
        log = (result.stdout + result.stderr).strip()
        if result.returncode or re.search(r"\bsorry\b|error:|warning:", log, re.I):
            raise RuntimeError(log or "Lean exited with status "+str(result.returncode))
        return log
    try:
        rel = os.path.relpath(src)
    except ValueError:
        rel = str(src)
    release = invoke("--version")
    log = invoke("-j", "2", rel)
    inspected = re.findall(r"^#print axioms (SRAP\.\w+)", code, re.M)
    standard = {"classical.choice", "quot.sound", "propext", "no axioms"}
    messages = set(log.splitlines())
    if not messages or not messages.issubset(standard):
        raise ValueError("Unexpected Lean axiom output: "+log)
    return dict(version=release, type_checked=True, axioms_inspected=inspected,
                standard_dependencies=sorted(messages-{"no axioms"}),
                declared_theorems=len(re.findall(r"^theorem ", code, re.M)),
                log=log.splitlines())


def confirm_export(source, results):
    """Parse the exported text again in fresh solvers, with isolated scopes."""
    cases = source.split("(reset)")
    assert len(cases) == len(results)+1
    for rec, section in zip(results,cases[1:]):
        solver = formal.z.Solver()
        solver.set(timeout=25000)
        solver.from_string(section.replace("(check-sat)", ""))
        answer = str(solver.check())
        if answer != rec["negated_goal"]:
            raise AssertionError((rec["id"],answer))
    return len(results)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Path to the Lean 3 executable.")
    parser.add_argument("--output",type=Path,default=Path("replay"))
    args=parser.parse_args()
    print("1/6  Lean structural proofs",flush=True)
    kernel=type_check(args.lean)
    print("2/6  Z3 symbolic obligations and SMT-LIB replay",flush=True)
    formal_data=formal.run()
    smt="\n".join(formal.commands)
    replay_count=confirm_export(smt,formal_data["obligations"])
    assert (formal_data["refutations"],formal_data["negative_controls"])==(55,5)
    print("3/6  Special-tree DP, roots, cuts and subdivisions",flush=True)
    init=initial.run()
    assert (init["price_tables"],init["tight_root_direction_subdivision_cases"])==(300,140)
    print("4/6  Thin-set DP against an independent exhaustive reference",flush=True)
    dp=thin_oracle.run()
    assert (dp["instances"],dp["subsets_examined"],dp["feasible_subsets"])==(344,72148,12514)
    print("5/6  Tight instances, all real edge subsets",flush=True)
    lower=tight.check_barrier()
    assert sum(r["nonempty_masks"] for r in lower)==491
    print("6/6  Normalization and lifted cuts",flush=True)
    normal=normalize.main()
    assert (normal["checked"],normal["multiple_blocks"],normal["physical_subset"])==(96854,8773,492)
    try:
        zversion=version("z3-solver")
    except PackageNotFoundError:
        zversion=formal.z.get_version_string()
    included=["../src/PaperCore.lean","formal.py","initial.py","normalize.py","thin_oracle.py","tight.py","check.py"]
    report=dict(status="PASS",scope="Partial formalization with separate finite tests",
                python=platform.python_version(),z3_solver=zversion,lean=kernel,
                symbolic={k:v for k,v in formal_data.items() if k!="obligations"},
                smt2_replayed=replay_count,initialization=init,thin_optimizer=dp,normalization=normal,
                tight=dict(instances=lower,nonempty_targets=sum(x["nonempty_masks"] for x in lower),
                           edge_subsets=sum(x["edge_subsets"] for x in lower)),
                source_sha256={f:sha256((HOME/f).read_bytes()).hexdigest() for f in included})
    out=args.output
    out.mkdir(parents=True,exist_ok=True)
    (out/"obligations.smt2").write_text(smt,encoding="utf-8")
    record(out/"formal_results.json",formal_data)
    record(out/"results.json",report)
    print("PASS. Reports saved to",out)


if __name__=="__main__":
    main()
