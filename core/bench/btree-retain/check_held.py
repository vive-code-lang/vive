"""Exercise physical allocation refusal, affine boxed identity and real Rust retain."""
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys
from support import check_retain, products, run, tape

here = Path(__file__).resolve().parent
issuer, out = map(Path, sys.argv[1:3])
is_set = sys.argv[3:] == ["set"]
kind = 3 if is_set else 2
arity = 1 if is_set else 2
proc = "held_set_case" if is_set else "held_case"
out.mkdir()
bins = issuer/".lake/build/bin"
src = here/"held.vive"
forever = (1 << 64)-1

def unpack(line):
    left,right = line.split("|")
    return list(map(int,left.split())), [tuple(map(int,pair.split(":"))) for pair in right.split()]

def execute(name, cases, stops):
    native_input = tape((*case, stop[0]) for case,stop in zip(cases,stops,strict=True))
    stock_input = tape((*case, stop[1]) for case,stop in zip(cases,stops,strict=True))
    expected = run([out/"stock",*(["set"] if is_set else [])],stock_input)
    actual = run([out/"release"],native_input)
    assert run([out/"fatal"],native_input) == actual
    (out/(name+"-native-input.tsv")).write_text(native_input)
    (out/(name+"-native-output.tsv")).write_text(actual)
    (out/(name+"-rust-input.tsv")).write_text(stock_input)
    (out/(name+"-rust-output.tsv")).write_text(expected)
    return zip(map(unpack,actual.splitlines()),map(unpack,expected.splitlines()),strict=True)

def identities(case):
    n,order,_,_ = case
    ranks = [i+1 if order==0 else n-i if order==1 else n-i//2 if i%2 else i//2+1 for i in range(n)]
    return [tag+rank for rank in [*ranks,n+1] for tag in ((1000,) if is_set else (1000,2000))]

checked = run([bins/"vive","check",src]).strip()
rust = run([os.environ["RUSTC"],"--version"]).strip()
assert rust.startswith("rustc 1.88.0 ")
run([os.environ["RUSTC"],"--edition=2021","-C","opt-level=3","-C","panic=unwind",here/"held.rs","-o",out/"stock"])
products(issuer,src,proc,out,["-DHELD","-DVIVE_OWNER_TRACE_CAPACITY=512"])

cases = [(n,shape,mask,halt) for n in (0,1,2,5,9,10,11,24,50,100)
         for shape,mask in product(range(3),(0,1,85,170,254,255)) for halt in sorted({0,n//2,forever})]
references, sample = [], []
panics = releases = removes = 0
prefixes = set()
for idx,(case,(native,stock)) in enumerate(zip(cases, execute("normal",cases,[(-1,-1)]*len(cases)),strict=True)):
    n,shape,mask,halt = case
    (attempts,ok,*image),physical = native
    (expected,panic,*events),rust_drops = stock
    assert ok==expected==1 and image==events, (case,native,stock)
    ids = sorted(i for i,_ in physical)
    assert len(ids)==len(set(ids))==arity*(n+1) and ids[-1]==attempts-1,(case,ids,attempts)
    created = dict(zip(ids,identities(case),strict=True))
    assert [(created[i],v) for i,v in physical]==rust_drops,(case,physical,rust_drops)
    if n: prefixes.add(ids[0])
    panics += panic
    removes += sum((v>>60)==2 for v in image)
    releases += len(physical)
    if n <= 24 and (idx%17==0 or case in ((10,2,85,5),(24,1,254,forever))):
        references.append((kind,*case,999,1,*image))
        sample.append((case,attempts,ids,created))
assert len(prefixes)==1, prefixes
initial = prefixes.pop()
denials, stops, maps = [], [], []
for case, attempts, ids, created in sample:
    for denied in range(attempts):
        if denied<initial:
            stop=-2
        elif denied in ids[:-arity]:
            stop=ids.index(denied)
        elif denied==ids[-arity]:
            stop=-4
        elif denied==ids[-1]:
            stop=-5
        else:
            stop=-3
        denials.append(case)
        stops.append((denied,stop))
        maps.append(created)
types = {}
for idx,(case,stop,created,(native,stock)) in enumerate(zip(denials,stops,maps,execute("denied",denials,stops),strict=True)):
    (attempts,ok,*image),physical = native
    (expected,panic,*events),rust_drops=stock
    assert ok==expected==0 and attempts==stop[0]+1 and image==events,(case,stop,attempts,ok,image,events)
    assert [(created[i],v) for i,v in physical]==rust_drops,(case,stop,physical,rust_drops)
    assert len(set(i for i,_ in physical))==len(physical)
    category = "initial" if stop[1]==-2 else "cursor" if stop[1]==-3 else "sentinel" if stop[1]<0 else "original"
    types[category]=types.get(category,0)+1
    if idx%8==0 or category=="cursor":
        references.append((kind,*case,stop[0],0,*image))
reference = check_retain(issuer, src, out, references)

library = ("std.btree_set (SetRetain, SetRetainVisit, btree_set_retain_key, btree_set_retain_remove)"
           if is_set else "std.btree (BTreeRetain, BTreeRetainVisit, btree_retain_key, btree_retain_remove)")
loan_probe=f"""import {library}
resource Duty order rank:word box:owner
proc held_case in visit:BTreeRetainVisit<Duty,Duty> key?:Duty scan?:BTreeRetain<Duty,Duty> ok key scan err visit
  locals loan:ref<BTreeRetainVisit<Duty,Duty>> resident:ref<Duty>
  ref.local loan visit
  call btree_retain_key<Duty,Duty> loan resident else missing
  call btree_retain_remove<Duty,Duty> visit key scan else refused
  drop resident
  drop loan
  return ok
refused:
  drop resident
  drop loan
  return err
missing:
  drop loan
  return err
end
"""
if is_set:
    loan_probe=loan_probe.replace("BTreeRetainVisit<Duty,Duty>","SetRetainVisit<Duty>").replace("BTreeRetain<Duty,Duty>","SetRetain<Duty>")
    loan_probe=loan_probe.replace("btree_retain_key<Duty,Duty>","btree_set_retain_key<Duty>").replace("btree_retain_remove<Duty,Duty>","btree_set_retain_remove<Duty>")
refusals = {}
for name,body,reason in (
    ("lost-item","resource Duty payload:owner\nproc held_case in item:Duty ok - err -\n  drop item\n  return ok\nend\n","disposer"),
    ("live-key",loan_probe,"live read span or reference"),
):
    path=out/(name+".vive")
    path.write_text(body)
    for action,argv in (("check",[bins/"vive","check",path]),("export",[bins/"nativeC","export",path,"held_case","vive_invalid"])):
        p=subprocess.run(argv,text=True,capture_output=True)
        assert p.returncode==1 and reason in p.stderr,(name,action,p.stderr)
        refusals[name+"/"+action]=p.stderr.strip()
summary = dict(source=run(["git","-C",here,"rev-parse","HEAD"]).strip(),issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
               checked=checked,rust=rust,histories=len(cases),caught_panics=panics,removed=removes,original_releases=releases,
               denials=len(denials),denial_categories=types,reference=reference,refusals=refusals)
(out/"qualification.json").write_text(json.dumps(summary,indent=2)+"\n")
print(summary)
