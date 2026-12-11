"""Hold two chunks and an earlier probe while all mandatory residents stay live."""
import argparse
import json
from itertools import product
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
BIN=CORE/".lake/build/bin"

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import Call, check_calls, native_rows


def check(source, tmp):
    sp.run([BIN/"vive","check",source],check=True)
    (tmp/"unit.c").write_bytes(sp.check_output([BIN/"nativeC","export",source,"held_split","vive_held"]))
    exe=tmp/"held"
    sp.run([os.getenv("CC","clang"),"-O2","-std=c11","-fsanitize=address,undefined","-fno-sanitize-recover=all",
            "-I",CORE/"runtime","-I",tmp,HERE/"held.c","-o",exe],check=True)
    choices=(0,1,(1<<64)-1);rows=list(product(choices,choices,choices,(-1,0,1,2,3,4)))
    lines = native_rows(exe, rows)
    (tmp/"native.tsv").write_text("\n".join(lines)+"\n")
    samples = []
    for i,((a,b,c,deny),line) in enumerate(zip(rows,lines,strict=True)):
        ok=not 0<=deny<4
        h=7
        for x in [b,c,a,a]:h=(h*33+x)%2**64
        count=3 if ok else max(0,deny-1)
        released=[f"{j+1},16,{[a,b,c][j]}" for j in reversed(range(count))]
        exp=" ".join([str(int(ok)),str(h if ok else 0),str(4 if ok else deny+1),*released])
        assert exp==line,(a,b,c,deny,exp,line)
        if i%11==0 or a==b==c and deny>=0:
            samples.append(Call("held_split", (a, b, c), h if ok else None, fuel=2_000_000, deny=deny))
    observed = check_calls(source, samples, CORE)
    references = [dict(case=c.args, deny=c.deny, output=row) for c, row in zip(samples, observed)]
    (tmp/"references.json").write_text(json.dumps(references)+"\n")
    print(len(rows),"mandatory-resource histories;",len(references),"Reference; retained first probe and first chunk through later traversal")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",nargs="?",type=Path,default=HERE/"held.vive")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        check(args.source.resolve(),Path(folder))
