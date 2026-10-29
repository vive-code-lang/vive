import os
from pathlib import Path
import subprocess

here = Path(__file__).resolve().parent

def run(argv, inp=None):
    p = subprocess.run(argv, input=inp, text=True, capture_output=True)
    if p.returncode:
        raise RuntimeError((list(map(str, argv)), p.returncode, p.stdout[-350:], p.stderr[-2000:]))
    return p.stdout

def tape(rows):
    return "".join(" ".join(map(str, row))+"\n" for row in rows)

def products(issuer, src, proc, path, extra=()):
    path.mkdir(exist_ok=True)
    export = issuer/".lake/build/bin/nativeC"
    (path/"unit.c").write_text(run([export,"export",src,proc,"vive_"+proc]))
    for name, flags in (("release",["-O3"]),("fatal",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
        run([os.environ["CC"],*flags,"-std=c11","-DPROBE=vive_"+proc,*extra,
             "-I",issuer/"runtime","-I",path,here/"native.c","-o",path/name])
