"""Exercise refusal and partial cancellation on each concrete collection."""
from pathlib import Path
import os
import subprocess
import sys

from client import render

here = Path(__file__).resolve().parent
issuer,out = map(Path, sys.argv[1:])
out.mkdir()
bins = issuer/".lake/build/bin"
for kind in ("vector", "deque"):
    directory = out/kind
    directory.mkdir()
    src = directory/"edges.vive"
    src.write_text(render("edges", kind))
    subprocess.run([bins/"vive","check",src],check=True)
    with (directory/"unit.c").open("w") as f:
        subprocess.run([bins/"nativeC","export",src,"edges","vive_edges"],stdout=f,check=True)
    for name,flags in (("release",["-O3"]),("sanitized",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
        exe = directory/name
        subprocess.run([os.environ["CC"],*flags,"-std=c11","-I",issuer/"runtime","-I",directory,
                        here/"edges.c","-o",exe],check=True)
        result = subprocess.check_output([exe],text=True)
        (directory/(name+".tsv")).write_text(result)
    assert (directory/"release.tsv").read_bytes() == (directory/"sanitized.tsv").read_bytes()
    print(kind,result.strip().replace("\n"," / "),flush=True)
