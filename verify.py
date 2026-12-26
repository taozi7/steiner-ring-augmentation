"""Rebuild only from *.lean sources, check every project theorem, and replay
their joint kernel export with Lean's standalone checker. Python 3.10+.
"""
import argparse
from pathlib import Path
import hashlib, os, re, shutil, subprocess, sys, tempfile, json

ROOT=Path(__file__).resolve().parent
VERSION="3.51.1"
REV="65a1391a0106c9204fe45bc73a039f056558cb83"
ALLOWED={"classical.choice","propext","quot.sound"}
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def require(value, msg):
    if not value: raise RuntimeError(msg)

def declarations(files):
    names={}
    for f in files:
        src=f.read_text(encoding="utf-8")
        require(not re.search(r"\b(sorry|admit|axiom|constant|unsafe|sorryAx|sorries|admitted)\b",src),f.name+" placeholder or unchecked declaration")
        ns=[]
        for i,line in enumerate(src.splitlines(),1):
            decl=re.match(r"^(namespace|end|lemma|theorem) ([\w.']+)",line)
            if not decl:continue
            kind,n=decl.groups()
            if kind=="namespace":
                ns.append(n)
            elif kind=="end":
                require(ns.pop()==n,f.name+" unexpected end")
            else:
                name=".".join([*ns,n])
                require(name not in names,name+" duplicate")
                names[name]={"file":"src/"+f.name,"line":i}
        require(not ns, f.name+" unclosed namespace")
    return names

def exports(file,names):
    ids={0:""}
    found=set()
    ax=set()
    with file.open(encoding="utf-8") as rows:
        for row in rows:
            a=row.rstrip("\n").split(" ",3)
            if len(a)==4 and a[1]=="#NS":
                parent=ids.get(int(a[2]),"<internal>")
                ids[int(a[0])]=parent+"."+a[3] if parent else a[3]
            elif a[0]=="#AX":
                ax.add(ids[int(a[1])])
            elif a[0]=="#DEF" and ids.get(int(a[1])) in names:
                found.add(ids[int(a[1])])
    require(not (ax-ALLOWED),"unapproved exported axioms "+repr(ax-ALLOWED))
    require(found==set(names),"theorems missing from export "+repr(set(names)-found))
    return sorted(ax)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",type=Path,required=True,help="Lean 3.51.1 executable")
    p.add_argument("--mathlib",type=Path,required=True,help="directory containing mathlib3/src")
    p.add_argument("--output",type=Path,default=Path("replay"))
    p.add_argument("--strict",action="store_true",help="set trust level 0 also while importing compiled dependencies")
    a=p.parse_args()
    lean=a.lean.resolve()
    checker=lean.with_name("leanchecker"+lean.suffix)
    std=lean.parents[1]/"lib/lean/library"
    math=a.mathlib.resolve()/"src"
    dest=a.output.resolve()
    dest.mkdir(parents=True,exist_ok=True)
    for f in (lean,checker,std/"init",math/"data/real/basic.olean"):
        require(f.exists(),"missing "+str(f))
    files=sorted((ROOT/"src").glob("*.lean"))
    names=declarations(files)
    print("Checking",len(names),"theorems in",len(files),"source files.",flush=True)
    work=Path(tempfile.mkdtemp(dir=dest,prefix="build_"))
    for f in files: shutil.copyfile(f,work/f.name)
    env=os.environ.copy()
    env["LEAN_PATH"]=os.pathsep.join(map(str,(work,math,std)))
    def command(args,log):
        with (dest/log).open("wb") as f:
            proc=subprocess.run(list(map(str,args)),env=env,cwd=work,stdout=f,stderr=subprocess.STDOUT)
        result=(dest/log).read_text(encoding="utf8",errors="replace")
        if proc.returncode or re.search(r"warning:|error:|\bsorry\b",result,re.I):
            print(result[-2400:],flush=True)
            raise RuntimeError("see "+str(dest/log))
        return result.strip()
    v=command([lean,"--version"],"version.log")
    require(VERSION in v,"wrong Lean version "+v)
    audit="\n".join(["import "+f.stem for f in files]+["#print axioms "+n for n in names])+"\n"
    (work/"Audit.lean").write_text(audit,encoding="utf8")
    (dest/"Audit.lean").write_text(audit,encoding="utf8")
    print("1/3  Rebuilding from a fresh directory",flush=True)
    command([lean,"--make","-j","4","Audit.lean"],"compile.log")
    for f in files:require((work/f.with_suffix(".olean").name).exists(),"module did not compile "+f.name)
    out=dest/"theorems.export"
    print("2/3  Checking dependencies and exporting proof terms",flush=True)
    args=[lean,"-j","4"]+(["--trust=0"] if a.strict else [])
    args+=["--only-export="+n for n in names]+["--export="+str(out),"Audit.lean"]
    result=command(args,"axioms.log")
    lines=set(result.splitlines())
    require(lines and lines<=ALLOWED|{"no axioms"},"unexpected axiom output "+str(lines))
    ax=exports(out,names)
    print("3/3  Replaying the entire export with leanchecker",flush=True)
    log=command([checker,out],"checker.log")
    match=re.search(r"checked (\d+) declarations",log)
    require(match is not None,"missing leanchecker completion message")
    report=dict(status="PASS",scope="Conditional graph-to-search theorem and subsidiary theorems. See SCOPE.md.",
        lean=v,mathlib3_commit=REV,trust_zero_on_import=a.strict,
        modules=len(files),theorems=len(names),
        from_previous_core=sum(f["file"]=="src/PaperCore.lean" for f in names.values()),
        kernel_declarations_including_dependencies=int(match[1]),
        exported_axioms=ax,export_sha256=sha(out),sources={f.name:sha(f) for f in files},index=names)
    (dest/"report.json").write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n",encoding="utf8")
    print("PASS",log,len(names),"named theorem definitions present.",flush=True)
if __name__=="__main__":main()
