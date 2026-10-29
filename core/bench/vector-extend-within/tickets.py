"""Partial extension, premature finish and extra-clone refusal on non-disposable payloads."""
from pathlib import Path
import os
import subprocess
import sys

here=Path(__file__).resolve().parent
issuer,out=map(Path,sys.argv[1:]);out.mkdir()
src=here/"tickets.vive";bins=issuer/".lake/build/bin"
subprocess.run([bins/"vive","check",src],check=True)
with (out/"unit.c").open("w") as f:
    subprocess.run([bins/"nativeC","export",src,"ticket_within","vive_ticket_within"],stdout=f,check=True)
for name,flags in (("release",["-O3"]),("sanitized",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
    exe=out/name
    subprocess.run([os.environ["CC"],*flags,"-std=c11","-I",issuer/"runtime","-I",out,here/"tickets.c","-o",exe],check=True)
    (out/(name+".tsv")).write_bytes(subprocess.check_output([exe]))
assert (out/"release.tsv").read_bytes()==(out/"sanitized.tsv").read_bytes()
print((out/"release.tsv").read_text(),end="")
