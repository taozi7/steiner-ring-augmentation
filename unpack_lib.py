"""Unpack Lean sources and matching compiled modules into a private directory."""
import hashlib
from pathlib import Path
import tarfile
import shutil
import sys

def unpack(where):
    target = where/'mathlib'
    for name,digest,ext,strip in [
        ('mathlib.tar.gz','bff93aff8e652abae578de63af358e870c9ec2f45812ce12533e49070cf727a6','.lean',1),
        ('mathlib.tar.xz','a12ac02e6d7748e5e38eb96d8182ac75f7332f578d8d6cb8a668a2ae578c586e','.olean',0)]:
        path=where/name
        if hashlib.sha256(path.read_bytes()).hexdigest()!=digest:
            raise ValueError(name+' checksum mismatch')
        n=0
        with tarfile.open(path,'r|*') as tar:
            for f in tar:
                parts=f.name.split('/')[strip:]
                if not f.isfile() or not f.name.endswith(ext) or not parts or parts[0]!='src':continue
                dest=target.joinpath(*parts)
                if any(p in ('','..','.') or '\\' in p or ':' in p for p in parts) or not dest.resolve().is_relative_to(target.resolve()):raise ValueError(f.name)
                dest.parent.mkdir(parents=True,exist_ok=True)
                with tar.extractfile(f) as inp, dest.open('wb') as out:shutil.copyfileobj(inp,out)
                n+=1
        print(n,ext,flush=True)
if __name__=='__main__':unpack(Path(sys.argv[1]))
