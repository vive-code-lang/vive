"""Build in original insertion order, split, and independently edit both results against Rust."""
import argparse
import itertools
import json
import os
from pathlib import Path

from check_words import CORE, HERE, run


def qualify(out,issuer):
    out.mkdir()
    source=HERE/"measure.vive"
    emit=issuer/".lake/build/bin/nativeC"
    unit=out/"online.c"
    unit.write_text(run([emit,"export",source,"online_split_word_map","vive_online","--trust-foreign-module",source]))
    rows=[]
    for n,width,shape in itertools.product((0,1,9,17,65,129,257),(1,3,8,16,63),range(3)):
        for q in sorted({0,1,n,n+1,2*width-1,2*width,2*width+1,2*n+1}):
            rows.extend((n,q,shape,width,mode) for mode in range(4))
    for width,shape in itertools.product((127,256),(0,2)):
        rows.extend((65536,q,shape,width,0) for q in (0,32768,65535,65536,65537,131072))
    for n in (64,4096,65536):
        for width in (127,256):
            rows.extend((n,q,3,width,mode) for q in (0,n//2,n,2*n) for mode in ((0,) if n==65536 else range(4)))
    tape="".join(" ".join(map(str,row))+"\n" for row in rows)
    (out/"cases.tsv").write_text(tape)
    rust=os.environ["RUSTC"]
    version=run([rust,"--version"]).strip()
    assert version.startswith("rustc 1.88.0 ")
    run([rust,"--edition=2021","-Copt-level=3",HERE/"online_stock.rs","-o",out/"stock"])
    expected=run([out/"stock"],tape)
    (out/"stock.tsv").write_text(expected)
    for name,flags in (("release",["-O3","-march=x86-64-v3","-DPROFILE"]),("fatal",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
        exe=out/name
        run([os.environ["CC"],*flags,"-std=c11","-DONLINE","-I",issuer/"runtime",unit,HERE/"word_host.c","-o",exe])
        actual=run([exe],tape)
        if actual!=expected:
            bad=next((case,a,b) for case,a,b in zip(rows,actual.splitlines(),expected.splitlines(),strict=True) if a!=b)
            raise AssertionError((name,bad))
    results=dict(cases=len(rows),online_edits=sum(r[4]!=0 for r in rows),large=sum(r[0]==65536 for r in rows),scattered=sum(r[2]==3 for r in rows),
                 source=run(["git","-C",CORE,"rev-parse","HEAD"]).strip(),issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),rust=version)
    (out/"qualification.json").write_text(json.dumps(results,indent=2)+"\n")
    print(json.dumps(results),flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--issuer",required=True,type=Path)
    p.add_argument("--out",required=True,type=Path)
    args=p.parse_args();qualify(args.out,args.issuer)
