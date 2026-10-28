"""Hold two chunks and an earlier probe while all mandatory residents stay live."""
import argparse
import json
from itertools import product
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
BIN=CORE/".lake/build/bin"
def check(source, tmp):
    sp.run([BIN/"vive","check",source],check=True)
    (tmp/"unit.c").write_bytes(sp.check_output([BIN/"nativeC","export",source,"held_split","vive_held"]))
    exe=tmp/"held"
    sp.run([os.getenv("CC","clang"),"-O2","-std=c11","-fsanitize=address,undefined","-fno-sanitize-recover=all",
            "-I",CORE/"runtime","-I",tmp,HERE/"held.c","-o",exe],check=True)
    choices=(0,1,(1<<64)-1);rows=list(product(choices,choices,choices,(-1,0,1,2,3,4)))
    lines=sp.check_output([exe],text=True,input="".join(" ".join(map(str,row))+"\n" for row in rows)).splitlines()
    (tmp/"native.tsv").write_text("\n".join(lines)+"\n")
    references=[]
    for i,((a,b,c,deny),line) in enumerate(zip(rows,lines,strict=True)):
        ok=not 0<=deny<4
        h=7
        for x in [b,c,a,a]:h=(h*33+x)%2**64
        count=3 if ok else max(0,deny-1)
        released=[f"{j+1},16,{[a,b,c][j]}" for j in reversed(range(count))]
        exp=" ".join([str(int(ok)),str(h if ok else 0),str(4 if ok else deny+1),*released])
        assert exp==line,(a,b,c,deny,exp,line)
        if i%11==0 or a==b==c and deny>=0:
            opts=["--deny-allocation",str(deny)] if deny>=0 else []
            result=json.loads(sp.check_output([BIN/"nativeC","reference",source,"held_split",*map(str,[a,b,c]),*opts,"--fuel","2000000"]))
            assert result==dict(status="ok" if ok else "err",result=h if ok else None)
            references.append(dict(case=[a,b,c],deny=deny,output=result))
    (tmp/"references.json").write_text(json.dumps(references)+"\n")
    print(len(rows),"mandatory-resource histories;",len(references),"Reference; retained first probe and first chunk through later traversal")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",nargs="?",type=Path,default=HERE/"held.vive")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        check(args.source.resolve(),Path(folder))
