"""Settle mandatory values exactly once across mutation, early close, refill and all exercised refusals."""
from itertools import product
from pathlib import Path
import json
import os
import subprocess as sp
import sys

here=Path(__file__).resolve().parent
core=here.parents[1]
sys.path.insert(0, str(core.parent))
from core.tests.integration.reference_cases import Call, check_calls, owner_trace
out,issuer=map(Path,sys.argv[1:]);out.mkdir()
bins=issuer/".lake/build/bin"
src=here/"held.vive"


def run(*args,data=None):
    p=sp.run(args,input=data,capture_output=True,text=True)
    if p.returncode:raise RuntimeError((list(map(str,args)),p.returncode,p.stderr[-1800:]))
    return p.stdout


def model(n,mode,refill,deny):
    attempts=0;events=[];cap=0
    def allocate(tag=None):
        nonlocal attempts
        pos=attempts;attempts+=1
        if pos==deny:return False
        if tag is not None:events.append((pos,16,tag))
        return True
    def outcome(ok):
        return int(ok),sum(tag+1 for _,_,tag in events) if ok else 0,attempts,sorted(events)
    for i in range(n):
        if not allocate(i):return outcome(False)
        if i==cap-cap//4:
            if not allocate():return outcome(False)
            cap=max(8,2*cap)
    if not n or not mode:return outcome(True)
    if mode==2 and not allocate(47):return outcome(True)
    if refill and allocate(32):
        live=n-int(mode==1)
        if live==cap-cap//4:allocate()
    return outcome(True)


(out/"check.stdout").write_text(run(bins/"vive","check",src))
(out/"unit.c").write_text(run(bins/"nativeC","export",src,"held_filter","vive_held_map_filter"))
host=out/"host.c";host.write_text('''#include "owner_trace.h"
#include "unit.c"
int main(void) {
    unsigned n,mode,refill;int deny;
    while(scanf("%u %u %u %d",&n,&mode,&refill,&deny)==4) {
        trace_begin(deny);uint64_t result=0;
        bool ok=vive_held_map_filter(n,mode,refill,&result);
        trace_print(ok,result);
    }
}
''')
run(os.environ.get("CC","clang-18"),"-std=c11","-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all",
    "-I",issuer/"runtime","-I",core/"bench/owned-vector",host,"-o",out/"native")
cases=list(product((0,1,4,6,7,9),range(3),range(2)))
trials=[(*c,d) for c in cases for d in (-1,*range(model(*c,-1)[2]+1))]
inputs="".join(" ".join(map(str,c))+"\n" for c in trials)
raw=run(out/"native",data=inputs)
(out/"cases.tsv").write_text(inputs);(out/"native.tsv").write_text(raw)
sample=[];release_count=0
for i,(c,line) in enumerate(zip(trials,raw.splitlines(),strict=True)):
    ok,value,attempts,events=owner_trace(line)
    expect=model(*c)
    assert (ok,value,attempts,sorted(events))==expect,(c,line,expect)
    release_count+=len(events)
    if c[-1]==-1 or i%13==0:
        sample.append(Call("held_filter", c[:3], value if ok else None, deny=c[-1], fuel=4_000_000))
results=check_calls(src,sample,issuer)
refs=[((*call.args,call.deny),row) for call,row in zip(sample,results,strict=True)]
(out/"reference.json").write_text(json.dumps(refs)+"\n")
lib = "std.owned_map_core (HashMapFilter, HashMapFilterVisit, map_filter_key, map_filter_take)"
negatives={
    "abandon-scan":("disposer","""proc bad in scan:HashMapFilter<word,word> ok - err -
  drop scan
  return ok
end"""),
    "hold-key":("live","""proc bad in visit:HashMapFilterVisit<word,word> ok - err -
  locals root:ref<HashMapFilterVisit<word,word>> key:ref<word> scan:HashMapFilter<word,word> actual:word seen:word
  ref.local root visit
  call map_filter_key<word,word> root key else failed
  call map_filter_take<word,word> visit scan actual else failed
  ref.word seen key
  fault
failed:
  fault
end"""),
    "private-position":("private","""proc bad in scan:ref<HashMapFilter<word,word>> pos?:ref<word>@scan ok = pos err =
  ref.field pos scan pos
  return ok
end"""),
    "mutable-key":("owner","""proc bad in key:ref<owner> value:word ok = err =
  owner.store key 0 value else refused
  return ok
refused:
  return err
end"""),
}
for label,(expected,source) in negatives.items():
    path=out/(label+".vive");path.write_text(f"import {lib}\n"+source+"\n")
    p=sp.run([bins/"vive","check",path],text=True,capture_output=True)
    (out/(label+".stderr")).write_text(p.stderr)
    assert p.returncode!=0 and expected in p.stderr.lower(),(label,p.stderr)
q=dict(source=run("git","-C",core,"rev-parse","HEAD").strip(),mandatory_histories=len(trials),
       reference=len(refs),original_releases=release_count,refusals=list(negatives))
(out/"qualification.json").write_text(json.dumps(q,indent=2)+"\n");print(q)
