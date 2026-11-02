"""Count an isolated checked swap and its one call edge in the complete deque workload."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from functools import cache
import gzip
from importlib.util import module_from_spec,spec_from_file_location
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parents[4]))
from benchmarks.studies.stdlib.deque_resident_swap.prepare import (
    HERE, ROOT, READER, ROLES, SOURCE, ISSUER, MARKER, build, issuer, options)

TABLE=ROOT/"core/bench/deque-swap/results/resident-swap/clang-cost.tsv"
SHAPES=("ends","self","adjacent","refused")
MASK=(1<<64)-1


@cache
def digest(n,front,shape,spare):
    ordered=list(reversed(range(front)))+list(range(front,n))
    a,b=((0,n-1),(n//2,n//2),(n//2-1,n//2),(n,n-1))[shape]
    accepted=0<=a<n and 0<=b<n
    if accepted:
        ordered[a],ordered[b]=ordered[b],ordered[a]
    result=11 if accepted else 13
    for value in ordered:
        result=(result*33+value)&MASK
    return result


def original():
    with gzip.open(HERE/"originals.json.gz","rt") as stream:
        raw=json.load(stream)
    if [digest(*case)for case in raw["cases"]]!=raw["gold"]:
        raise ValueError("original whole-deque digests differ from the independent model")
    for row in raw["reference"]:
        if row["answer"]!={"status":"ok","result":digest(*row["case"])}:
            raise ValueError(f"original reference disagrees for {row['kind'],row['case']}")
    with TABLE.open()as stream:
        cells=list(csv.DictReader(stream,delimiter="\t"))
    subjects={}
    for row in raw["marks"]:
        kind,n,front,shape,spare,role,whole,edge,mark=row
        if not 0 < edge == mark <= whole:
            raise ValueError(f"original whole edge and marked call differ for {row}")
        subjects[kind,n,front,shape,spare,role]=mark
    for row in cells:
        cell=(row["kind"],*map(int,(row[k]for k in ("n","front","shape","spare"))))
        if [subjects[(*cell,r)]for r in ("vive","clang")]!=[int(row["vive_Ir"]),int(row["clang_deque_Ir"])]:
            raise ValueError(f"original edge and table disagree for {cell}")
    return raw,subjects


def qualify(args,roles,kinds,raw):
    tape="".join(" ".join(map(str,c))+"\n"for c in raw["cases"])
    checks=[]
    references=[]
    for role in roles:
        for kind in kinds:
            dest=build(args,role,kind)
            for form in ("pristine","outlined"):
                proc=subprocess.run([dest/form],input=tape,text=True,capture_output=True,check=True)
                if list(map(int,proc.stdout.split()))!=raw["gold"]:
                    raise ValueError(f"{role}/{kind}/{form} changed the complete deque output")
                checks.append({"role":role,"kind":kind,"form":form,"cases":len(raw["gold"])})
            if args.references and role in ISSUER:
                core=issuer(args,ISSUER[role])
                for row in raw["reference"]:
                    if row["kind"]==kind:
                        cmd=[core/".lake/build/bin/nativeC","reference",dest/"cost.vive","swap_cost",*map(str,row["case"])]
                        answer=json.loads(subprocess.check_output(cmd,text=True))
                        if answer!=row["answer"]:
                            raise ValueError(f"{role}/{kind} reference disagrees for {row['case']}")
                        references.append(dict(role=role,kind=kind,case=row["case"],answer=answer))
    return checks,references


def profile(args,reader,destination,task):
    cell,role=task
    kind,n,front,shape,spare=cell
    exe=args.cache/"actors"/role/kind/"outlined"
    caller=("clang" if role=="clang" else "vive")+"_deque_swap_work"
    expected=digest(n,front,shape,spare)
    counts={}
    for scope,symbol in (("whole",caller),("swap",MARKER)):
        path=destination/f"{kind}-{n}-{front}-{shape}-{spare}-{role}-{scope}.callgrind"
        command=["valgrind","--tool=callgrind","--quiet","--collect-atstart=no","--toggle-collect="+symbol,
                 "--callgrind-out-file="+str(path),exe,*map(str,cell[1:])]
        result=subprocess.run(command,text=True,capture_output=True,check=True,env=os.environ|{"LD_BIND_NOW":"1"})
        if int(result.stdout)!=expected:
            raise ValueError(f"{role}/{cell}/{scope} changed the complete deque output")
        _,total,edges=reader(path,(MARKER,)if scope=="whole"else ())
        counts[scope]=total
        if scope=="whole":
            counts["edge"]=edges[MARKER]
    if counts["edge"]!=counts["swap"]:
        raise ValueError(f"whole-export edge differs from isolated resident swap for {role}/{cell}")
    return {"kind":kind,"n":n,"front":front,"shape":SHAPES[shape],"shape_id":shape,"spare":spare,
            "role":role,"whole_Ir":counts["whole"],"edge_Ir":counts["edge"],"swap_Ir":counts["swap"],"digest":expected}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--all",action="store_true",help="all 32 original word and owner geometries")
    parser.add_argument("--kind",choices=("word","owner"),action="append")
    parser.add_argument("--size",type=int,choices=(4096,65536),action="append")
    parser.add_argument("--front",choices=("straight","wrapped"),action="append")
    parser.add_argument("--shape",choices=SHAPES,action="append")
    parser.add_argument("--profiles",type=Path,help="keep both raw Callgrind products for every measured subject")
    parser.add_argument("--workers",type=int,default=1)
    parser.add_argument("--check-only",action="store_true")
    parser.add_argument("--references",action="store_true",help="also execute the original small Core reference histories")
    parser.add_argument("--regrade-only",action="store_true")
    parser.add_argument("--out",type=Path)
    args=parser.parse_args()
    raw,historical=original()
    cells=list(dict.fromkeys(k[:-1]for k in historical))
    filters=any((args.kind,args.size,args.front,args.shape))
    if args.all or filters:
        cells=[c for c in cells if (not args.kind or c[0]in args.kind) and (not args.size or c[1]in args.size)
               and (not args.front or ("wrapped" if c[2] else "straight")in args.front)
               and (not args.shape or SHAPES[c[3]]in args.shape)]
    else:
        cells=[("word",4096,2048,2,0)]
    roles=ROLES[args.comparison]
    record={"original_qualification":raw["provenance"],"regraded_original_marks":len(historical),
            "comparison":args.comparison,"source_roles":{r:SOURCE[r]for r in roles},
            "issuer_roles":{r:ISSUER[r]for r in roles if r in ISSUER},"host":platform.platform(),"cells":cells}
    if not args.regrade_only:
        record["checks"],record["reference"]=qualify(args,roles,dict.fromkeys(c[0]for c in cells),raw)
        if not args.check_only:
            spec=spec_from_file_location("scoped_ir",ROOT/READER)
            module=module_from_spec(spec)
            spec.loader.exec_module(module)
            with tempfile.TemporaryDirectory() as temporary:
                directory=args.profiles or Path(temporary)
                directory.mkdir(parents=True,exist_ok=True)
                tasks=[(c,role)for c in cells for role in roles]
                with ThreadPoolExecutor(args.workers)as pool:
                    records=list(pool.map(lambda task:profile(args,module.read,directory,task),tasks))
            for result in records:
                k=(result["kind"],result["n"],result["front"],result["shape_id"],result["spare"],result["role"])
                result["original_swap_Ir"]=historical.get(k)
            record["marks"]=records
    if args.out:
        args.out.parent.mkdir(parents=True,exist_ok=True)
        args.out.write_text(json.dumps(record,indent=2)+"\n")
    print(json.dumps({k:v for k,v in record.items() if k in ("comparison","regraded_original_marks","cells","marks")}))


if __name__=="__main__":
    main()
