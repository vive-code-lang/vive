"""Use the existing stock split and complete ordered digest on independently owned pages."""
import argparse
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
ORDERED = HERE.parent / "btree-order"


def run(argv, tape=None):
    result = subprocess.run(argv, input=tape, capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError((list(map(str,argv)), result.returncode, result.stdout[-400:], result.stderr[-1600:]))
    return result.stdout


def cases():
    rows = []
    for n in (0, 1, 9, 65, 257, 4096):
        for width in (1, 7, 16, 63, 128):
            # Include exact resident keys and gaps on both sides of directory seams.
            cuts = sorted({0, 1, 2*n+1, n, n+1, max(0,2*width-1), 2*width, 2*width+1, 2*width+2})
            for shape in range(3):
                rows.extend((n,q,shape,width) for q in cuts)
    for shape in (0,2):
        for width in (127,256):
            rows.extend((65536,q,shape,width) for q in (0,16384,65535,65536,65537,98304,131072))
    return rows


def digest(n,q):
    value=7
    for upper in (False,True):
        if upper:value=(value*33+0xfeed)%(1<<64)
        for k in range(1,2*n,2):
            if (k>=q)==upper:
                value=((value*33+k)*33+k+2000000)%(1<<64)
    return value


def build(out, issuer):
    emit = issuer/".lake/build/bin/nativeC"
    cc = os.environ["CC"]
    rust = os.environ["RUSTC"]
    version = run([rust,"--version"]).strip()
    assert version.startswith("rustc 1.88.0 ")
    flags = ["-std=c11","-I",issuer/"runtime"]
    bins = {}
    for role,src,name,symbol in (("pages",HERE/"measure.vive","page_split_word_map","vive_pages"),
                                 ("flat",ORDERED/"split_cost.vive","split_word_map","vive_measure_map")):
        unit=out/(role+".c")
        unit.write_text(run([emit,"export",src,name,symbol,"--trust-foreign-module",src]))
        define = ["-DPAGES"] if role=="pages" else []
        for flavor,opts in (("native",["-O3","-march=x86-64-v3","-DPROFILE"]),
                            ("san",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
            dest=out/(role+"-"+flavor)
            run([cc,*flags,*opts,*define,unit,HERE/"word_host.c","-o",dest])
            bins[role+"-"+flavor]=dest
    lib=out/"libstock.a"
    run([rust,"--edition=2021","--crate-type=staticlib","-Copt-level=3","-Cpanic=abort",
         "-Ctarget-cpu=x86-64-v3",ORDERED/"split_cost.rs","-o",lib])
    dest=out/"rust"
    run([cc,"-O3","-march=x86-64-v3","-DPROFILE",HERE/"word_host.c",lib,"-ldl","-lm","-pthread","-o",dest])
    bins["rust"]=dest
    return bins,version


def main(out,issuer):
    out.mkdir()
    bins,version=build(out,issuer)
    rows=cases()
    tape="".join(" ".join(map(str,row))+"\n" for row in rows)
    (out/"cases.tsv").write_text(tape)
    # The original mixed-rank generator is a permutation for these n.
    expected=[digest(n,q) for n,q,_,_ in rows]
    for role,exe in bins.items():
        observed=list(map(int,run([exe],tape).split()))
        assert observed==expected,(role,next(((rows[i],a,b) for i,(a,b) in enumerate(zip(observed,expected)) if a!=b),None))
    result=dict(source=run(["git","-C",CORE,"rev-parse","HEAD"]).strip(),issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
                rust=version,cases=len(rows),large=sum(row[0]==65536 for row in rows),participants=list(bins))
    (out/"qualification.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",required=True,type=Path)
    parser.add_argument("--issuer",required=True,type=Path)
    args=parser.parse_args()
    main(args.out,args.issuer)
