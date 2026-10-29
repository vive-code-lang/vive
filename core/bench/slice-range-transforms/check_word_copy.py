"""Exercise the checked storage operation, including full-width invalid bounds."""
from itertools import product
from pathlib import Path
import json
import os
import subprocess as sp
import sys

issuer, ranges, out = map(Path, sys.argv[1:])
out.mkdir()
here=Path(__file__).resolve().parent
core=here.parents[1]
sys.path.insert(0,str(here))
from model import model
bins=issuer/'.lake/build/bin'

def run(args, data=None):
    p=sp.run(args, text=True, input=data, capture_output=True)
    if p.returncode: raise RuntimeError((list(map(str,args)),p.returncode,p.stderr[-2400:]))
    return p.stdout

examples = [
    (0,0,0,0),(0,0,0,1),(3,0,2,1),(3,1,3,0),(3,1,3,1),(3,0,0,3),
    (3,0,2,2),(3,2,1,0),(3,3,3,3),
]
maximum=2**64-1
examples += [(3,first,stop,dest) for first,stop,dest in product((0,2,maximum),(0,3,maximum),(0,3,maximum))]
cases=[(n,0,a,b,c,0,2,0) for n,a,b,c in examples]
source=ranges/'word/trace.vive'
native=ranges/'word/audit'
raw=run([native],''.join(' '.join(map(str,(*c,-1)))+'\n' for c in cases)).splitlines()
references=[]
for c,line in zip(cases,raw,strict=True):
    observed,body=line.split('|')
    check,_,marks=model(c,'word',-1)
    assert tuple(map(int,observed.split()))==marks
    assert tuple(map(int,body.split()))==check
    ref=json.loads(run([bins/'nativeC','reference',str(source),'ranges',*map(str,c),'--fuel','200000']))
    assert ref==dict(status='ok',result=check[1])
    references.append((c,marks,ref))
(out/'full-width.json').write_text(json.dumps(references)+'\n')
lib=os.path.relpath(core/'std/slice_range_transfer.vive',out)
invalid={
    'owning':("needs a buffer of scalar elements",'''resource Duty payload:owner
proc bad in vec:Vector<Duty> first:word stop:word dest:word ok = err =
  buffer.copy_within vec first stop dest ?
  return ok
end'''),
    'aggregate':("needs a buffer of scalar elements", """record Pair x:word y:word
proc bad in vec:Vector<Pair> first:word stop:word dest:word ok = err =
  buffer.copy_within vec first stop dest ?
  return ok
end"""),
    'direct_owner':("needs a buffer of scalar elements", """proc bad in vec:Vector<owner> first:word stop:word dest:word ok = err =
  buffer.copy_within vec first stop dest ?
  return ok
end"""),
    'borrowed':('live read span or reference','''proc bad in vec:Vector<word> first:word stop:word dest:word ok = err =
  locals item:ref<word>
  buffer.borrow item vec first else fail
  buffer.copy_within vec first stop dest else held
  drop item
  return ok
held:
  drop item
fail:
  return err
end'''),
    'readonly':("is not a buffer",'''proc bad in vec:ref<Vector<word>> first:word stop:word dest:word ok = err =
  buffer.copy_within vec first stop dest ?
  return ok
end'''),
}
diags=[]
for label,(expect,s) in invalid.items():
    path=out/(label+'.vive')
    path.write_text('import '+lib+'\n'+s+'\n')
    for mode,argv in [('check',[bins/'vive','check',path]),('export',[bins/'nativeC','export',path,'bad','bad'])]:
        p=sp.run(argv,text=True,capture_output=True)
        (out/(label+'-'+mode+'.stderr')).write_text(p.stderr)
        diags.append((label+'-'+mode,p.returncode,expect,p.stderr))
assert all(rc==1 and msg in err for _,rc,msg,err in diags),diags
q=dict(compiler=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),fixture=run(['git','-C',core,'rev-parse','HEAD']).strip(),
       cases=len(cases),reference=len(references),accepted=sum(v[1] for _,v,_ in references),negatives=diags)
(out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(q)
