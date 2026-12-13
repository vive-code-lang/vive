"""Exercise refusal and partial cancellation on each concrete collection."""
from pathlib import Path
import os
import subprocess
import sys

here = Path(__file__).resolve().parent
issuer,out = map(Path, sys.argv[1:])
out.mkdir()
bins = issuer/".lake/build/bin"
for kind, collection, init, pop in [
    ("vector", "Vector<owner>", "buffer.init seq 4 else empty", "buffer.take seq offered else discard_seq"),
    ("deque", "Deque<owner>", "call deque_init<owner> seq 4 else empty", "call deque_pop_back<owner> seq offered else discard_seq"),
]:
    directory = out/kind
    directory.mkdir()
    src = directory/"edges.vive"
    source = (here/"edges.vive.in").read_text()
    imports = "import std.owned_vector (Vector)" if kind == "vector" else "import std.owned_deque (Deque, deque_init, deque_pop_back)"
    for name,value in dict(C=collection, P=kind, INIT=init, POP=pop, IMPORTS=imports).items():
        source = source.replace(f"@{name}@", value)
    src.write_text(source)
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
