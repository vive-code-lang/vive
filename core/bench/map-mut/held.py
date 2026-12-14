"""Settle each mandatory resident or its replacement, including refusals during an open visit."""
from itertools import product
from pathlib import Path
import json
import os
import subprocess as sp
import sys

here=Path(__file__).resolve().parent
core=here.parents[1]
sys.path.insert(0, str(core.parent))
from core.tests.integration.reference_cases import Call, check_calls, native_rows, owner_trace
issuer,out=map(Path,sys.argv[1:]);out.mkdir()
def run(args):
    p=sp.run(args,capture_output=True,text=True)
    if p.returncode:raise RuntimeError((list(map(str,args)),p.returncode,p.stderr[-1200:]))
    return p.stdout
src = here / 'held.vive'
bins=issuer/'.lake/build/bin'
checked=run([bins/'vive','check',src])
(out/'unit.c').write_text(run([bins/'nativeC','export',src,'held_mut','vive_held']))
host=out/'host.c'
host.write_text('''#include "owner_trace.h"
#include "unit.c"
int main(void){
    unsigned n,limit,repl;int denied;
    while(scanf("%u %u %u %d",&n,&limit,&repl,&denied)==4){
        trace_begin(denied);
        uint64_t result=0;
        bool ok=vive_held(n,limit,repl,&result);
        trace_print(ok,result);
    }
}''')
run([os.environ['CC'],'-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all','-std=c11',
    '-I',issuer/'runtime','-I',core/'bench/owned-vector',host,'-o',out/'held'])
cases=list(product((0,1,5,8),(0,1,3,15),(0,1)))
def parse(line):
    ok,answer,attempts,records=owner_trace(line)
    assert len(records)==len({a for a,_,_ in records}) and all(n==16 for _,n,_ in records)
    return ok,answer,attempts,[v for _,_,v in records]
first=native_rows(out/'held',((*c,-1) for c in cases))
denied=[];sample=[];releases=0
for (n,limit,repl),line in zip(cases,first,strict=True):
    ok,answer,attempts,tags=parse(line);seen=min(n,limit)
    assert ok and sorted(tags)==sorted(list(range(n))+(list(range(64,64+seen)) if repl else []))
    assert answer==sum(t+1 for t in tags)*257+seen
    releases+=len(tags)
    denied.extend((n,limit,repl,i) for i in range(attempts))
    if (limit,repl) in ((1,1),(15,0)):
        sample.append(Call('held_mut',(n,limit,repl),answer,fuel=1_000_000))
references=check_calls(src,sample,issuer)
second=native_rows(out/'held',denied);interrupts=0
for (n,limit,repl,deny),line in zip(denied,second,strict=True):
    ok,answer,attempts,tags=parse(line)
    assert attempts==deny+1
    if ok:
        seen=sum(v>=64 for v in tags)
        assert repl and seen<min(n,limit) and sorted(tags)==sorted(list(range(n))+list(range(64,64+seen)))
        assert answer==sum(t+1 for t in tags)*257+seen
        interrupts+=1
    else:assert answer==0
    releases+=len(tags)
(out/'normal.tsv').write_text('\n'.join(first)+'\n');(out/'denied.tsv').write_text('\n'.join(second)+'\n')
q=dict(source=run(['git','-C',core,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
       checked=checked.strip(),normal=len(first),denied=len(second),interrupted_visits=interrupts,releases=releases,reference=len(references))
(out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(q)
