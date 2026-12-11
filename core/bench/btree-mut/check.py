"""Compare exact visits, restored map images and original owner identities with Rust."""
import argparse
import gzip
import itertools
import json
import os
import random
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
MAX = (1 << 64) - 1
NO_DENIAL = 1_000_000
sys.path.insert(0, str(CORE.parent))
from core.bench.host_oracle import check_history, word_view
from core.tests.integration.reference_cases import Call


def map_call(n, mode, prune, lo, hi, bounds, mask, limit, api, denied, ok, *words):
    dst, after = word_view(words, 4 + 3 * n)
    return Call("mutable_image", (n, mode, prune, lo, hi, bounds, mask, limit, api, dst),
                len(words) if ok else None, after=after, fuel=3_000_000,
                deny=-1 if denied == NO_DENIAL else denied)


def run(argv, rows=None):
    tape = "" if rows is None else "".join(" ".join(map(str,row))+"\n" for row in rows)
    result = subprocess.run(argv, input=tape, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError((list(map(str,argv)), result.stdout[-300:], result.stderr[-1800:]))
    return result.stdout

def corpus():
    rng = random.Random(81753)
    cases = []
    for n, mode, prune in itertools.product((0,1,4,9,10,23,97,257), range(2), range(2)):
        points = sorted({0,1,3,n,3*n//2,3*n,MAX-1,MAX})
        limits = (0,1,max(n//3,1),n,MAX)
        for flags in range(16):
            for j in range(5):
                lo,hi = rng.choice(points),rng.choice(points)
                end = (0,MAX,0xaaaaaaaaaaaaaaaa,rng.getrandbits(64))[j%4]
                cases.append((n,mode,prune,lo,hi,flags,end,limits[(flags+j)%5],0))
            cases.append((n,mode,prune,0,MAX,flags,0xb54d,MAX,0))
        for api, end, limit in itertools.product((1,2,3,4),(0,MAX,0xa5d6),limits):
            cases.append((n,mode,prune,0,MAX,0,end,limit,api))
        for flags, end, limit in itertools.product((0,3,7,15),(0,MAX,0xa5d6),limits):
            cases.append((n,mode,prune,3,2*n,flags,end,limit,5))
    return list(dict.fromkeys(cases))

def decode(line):
    body, events = line.split(" |")
    attempts, ok, *words = map(int, body.split())
    owners = [tuple(map(int,cell.split(":"))) for cell in events.split()]
    return attempts, ok, words, owners

def native(binaries, cases):
    fast, sanitized = (run([p],cases) for p in binaries)
    assert fast == sanitized
    return [decode(line) for line in fast.splitlines()]

def compile_products(out, issuer):
    native_c = issuer/".lake/build/bin/nativeC"
    src = HERE/"history.vive"
    (out/"unit.c").write_text(run([native_c,"export",src,"mutable_image","vive_mut_image"]))
    binaries=[]
    for name,flags in (("release",["-O3"]),("sanitized",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
        exe=out/name
        run([os.environ["CC"],*flags,"-std=c11","-I",out,"-I",issuer/"runtime",HERE/"host.c","-o",exe])
        binaries.append(exe)
    rust=os.environ["RUSTC"]
    version=run([rust,"--version"]).strip()
    assert version.startswith("rustc 1.88.0 ")
    run([rust,"--edition=2021","-Copt-level=3",HERE/"stock.rs","-o",out/"stock"])
    return binaries, version

def reject_examples(out, issuer):
    frontend=issuer/".lake/build/bin/vive"
    native_c=issuer/".lake/build/bin/nativeC"
    fixtures = {
        "unsettled": "no implicit disposer",
        "value-key": "BTreePairs",
        "borrowed-entry": "live read span or reference",
        "private-value-key": "private to its module",
        "double-next": "not definitely live",
    }
    for name, message in fixtures.items():
        source = HERE/"rejected"/(name+".vive")
        for tool, args in ((frontend, ["check",source]), (native_c, ["export",source,"bad","bad"])):
            result = subprocess.run([tool,*args],capture_output=True,text=True)
            diagnostic = result.stderr.partition(": ")[2]
            assert result.returncode and message in diagnostic, (name,result)
            (out/(name+"-"+tool.name+".stderr")).write_text(result.stderr)
    return len(fixtures)

def check_conservation(case, image, owners, base):
    n, visits, residents = case[0], image[1], image[2]
    prefix = len(base)-residents
    assert owners[:prefix] == base[:prefix]
    original = base[prefix:]
    final = owners[len(owners)-residents:]
    assert [tag for _,tag in final] == image[4+n:3+n+2*residents:2]
    if case[8] < 3:
        assert [i for i,_ in owners] == [i for i,_ in base]
        return []
    keys = image[3:3+visits]
    by_key = {tag: i for i,tag in original}
    replaced = owners[prefix:prefix+visits]
    assert replaced == [(by_key[k],k) for k in keys]
    assert len(owners) == len(base)+visits
    assert [k for _,k in final] == [k for _,k in original]
    ids = dict((k,i) for i,k in final)
    newer = [ids[k] for k in keys]
    assert len(set(newer)) == len(keys)
    assert newer == sorted(newer) and set(newer).isdisjoint(i for i,_ in base)
    touched = set(keys)
    assert all(i == ids[k] for i,k in original if k not in touched)
    return newer


def qualify(out, issuer):
    out.mkdir()
    binaries,version=compile_products(out, issuer)
    cases=corpus()
    shapes=sorted({c[:3] for c in cases})
    baseline_cases=[(*shape,0,MAX,0,0,0,0,-1) for shape in shapes]
    baselines=dict(zip(shapes,native(binaries,baseline_cases),strict=True))
    checks=dict(histories=0, bounded=0, rejected_bounds=0, original_residents=0,
                setup_denials=0, unchanged_after_open_denial=0, admitted_after_denial=0,
                replacements=0, replacement_histories=0, refused_replacements=0)
    references=[]
    with gzip.open(out/"histories.tsv.gz","wt") as raw:
        for batch in range(0,len(cases),80):
            part=cases[batch:batch+80]
            rust=[list(map(int,line.split())) for line in run([out/"stock"],part).splitlines()]
            actual=native(binaries,[(*c,-1) for c in part])
            for offset,(case,expected,(_,ok,image,owners)) in enumerate(zip(part,rust,actual,strict=True),batch):
                assert ok and expected==image,(case,expected,image)
                n=case[0]
                base_events=baselines[case[:3]][3]
                newer=check_conservation(case,image,owners,base_events)
                checks["original_residents"]+=image[2]
                checks["replacement_histories"]+=case[8]>=3
                checks["replacements"]+=len(newer)
                checks["histories"]+=1
                checks["bounded"]+=case[8] in (0,5)
                checks["rejected_bounds"]+=not image[0]
                print(*case,-1,ok,*image,file=raw)
                if n<=23 and offset%37==0:
                    references.append((*case, NO_DENIAL, ok, *image))
        for shape in shapes:
            if shape[0] not in (1,9,23): continue
            for api,mask in itertools.product((3,4,5),(0,MAX,0xb54d)):
                case=(*shape,0,MAX,3,mask,MAX,api)
                _,ok,image,owners=native(binaries,[(*case,-1)])[0]
                assert ok
                base=baselines[shape][3]
                ids=check_conservation(case,image,owners,base)
                failures=native(binaries,[(*case,i) for i in ids])
                prefixes=native(binaries,[(*case[:7],j,api,-1) for j in range(len(ids))])
                for j,(failed,stopped) in enumerate(zip(failures,prefixes,strict=True)):
                    _,ok,partial,events=failed
                    assert ok and failed[1:]==stopped[1:] and partial[1]==j
                    check_conservation(case,partial,events,base)
                    print(*case,ids[j],ok,*partial,file=raw)
                    checks["refused_replacements"]+=1
                    if shape==(9,0,1) and mask==0xb54d and j in (0,len(ids)-1):
                        references.append((*case,ids[j],ok,*partial))
        for shape in shapes:
            if shape[0] not in (0,1,9,23): continue
            for api in (0,1,2):
                case=(*shape,0,MAX,3 if not api else 0,0xb54d,MAX,api)
                attempts,_,admitted,_=native(binaries,[(*case,-1)])[0]
                base=baselines[shape]
                rejected=base[2].copy()
                rejected[0]=0
                for denied,(_,ok,image,owners) in enumerate(native(binaries,[(*case,i) for i in range(attempts)])):
                    if not ok:
                        assert not image
                        checks["setup_denials"]+=1
                    elif not image[0]:
                        assert image==rejected and owners==base[3],(case,denied,image,owners)
                        checks["unchanged_after_open_denial"]+=1
                    else:
                        assert image==admitted
                        checks["admitted_after_denial"]+=1
                    print(*case,denied,ok,*image,file=raw)
                    if shape[0]<=9 and (denied==0 or ok and not image[0] and api==0):
                        references.append((*case,denied,ok,*image))
    count = check_history(issuer, HERE / "history.vive", out, ((r, map_call(*r)) for r in references))
    checks["reference"] = f"{count} complete mutable map frames"
    checks["rejected_sources"]=reject_examples(out, issuer)
    checks.update(source=run(["git","-C",CORE,"rev-parse","HEAD"]).strip(),
                  issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),rust=version)
    (out/"qualification.json").write_text(json.dumps(checks,indent=2)+"\n")
    print(json.dumps(checks),flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,required=True)
    parser.add_argument("--issuer",type=Path,default=CORE,help="Core directory containing the selected native emitter")
    args=parser.parse_args()
    qualify(args.out,args.issuer)
