"""Exercise a mandatory clone through every real allocator failure and reject cross-root/copy escapes."""
from itertools import product
from pathlib import Path
import json
import os
import subprocess as sp
import sys

here=Path(__file__).resolve().parent;core=here.parents[1]
sys.path.insert(0,str(core.parent))
from core.tests.integration.reference_cases import Call, check_calls
out,issuer=map(Path,sys.argv[1:]);out.mkdir();bins=issuer/".lake/build/bin";src=here/"held.vive"
def run(*args,data=None):
    p=sp.run(args,input=data,capture_output=True,text=True)
    if p.returncode:raise RuntimeError((list(map(str,args)),p.returncode,p.stderr[-2000:]))
    return p.stdout

def model(n,limit,deny):
    attempts=0;src_events=[];clone_events=[]
    def allocate(tag=None,events=None):
        nonlocal attempts
        i=attempts;attempts+=1
        if i==deny:return False
        if events is not None:events.append((i,16,tag))
        return True
    def answer(ok):
        events=list(reversed(clone_events))+list(reversed(src_events))
        return (int(ok),(sum(e[2]+1 for e in events)+int(n>0)) if ok else 0,attempts),events
    if n and not allocate():return answer(False)
    for i in range(n):
        if not allocate(i,src_events):return answer(False)
    if n and not allocate():return answer(False)
    for i in range(min(n,limit)):
        if not allocate(i,clone_events):break
    return answer(True)

(out/"check.stdout").write_text(run(bins/"vive","check",src))
(out/"unit.c").write_text(run(bins/"nativeC","export",src,"held","vive_held"))
host=out/"host.c";host.write_text('''#include "owner_trace.h"
#include "unit.c"
int main(void){unsigned n,limit;int deny;
while(scanf("%u %u %d",&n,&limit,&deny)==3){uint64_t value=0;trace_begin(deny);
bool ok=vive_held(n,limit,&value);trace_print(ok,value);}return 0;}
''')
run(os.environ.get("CC","clang-18"),"-std=c11","-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all",
    "-I",issuer/"runtime","-I",core/"bench/owned-vector",host,"-o",out/"native")
trials=[(n,limit,d) for n,limit in product((0,1,3,7,9),(0,1,4,13)) for d in (-1,*range(model(n,limit,-1)[0][2]+1))]
data="".join(" ".join(map(str,r))+"\n" for r in trials);raw=run(out/"native",data=data)
(out/"cases.tsv").write_text(data);(out/"native.tsv").write_text(raw)
refs=[];releases=0
for i,(r,line) in enumerate(zip(trials,raw.splitlines(),strict=True)):
    status,events=model(*r);ok,value,attempts,*actual=line.split()
    assert tuple(map(int,(ok,value,attempts)))==status and [tuple(map(int,e.split(","))) for e in actual]==events,(r,line,status,events)
    releases+=len(events)
    if r[-1]==-1 or i%11==0:
        refs.append(Call("held",r[:2],status[1] if status[0] else None,deny=r[-1],fuel=3_000_000))
checked=check_calls(src,refs,issuer)
rows=[((*call.args,call.deny),row) for call,row in zip(refs,checked,strict=True)]
(out/"reference.json").write_text(json.dumps(rows)+"\n")
duty=os.path.relpath(here/"duty.vive",out)
bad={
    "crossed-source":("scoped record belongs to a different view","""proc bad in a:slice<word> b:slice<word> scan:SliceClone<word>@a ok a b err a b
  locals slot:SliceCloneSlot<word>@b item:ref<word>
  call slice_clone_next<word> b scan slot item else refused
  fault
refused:
  fault
end"""),
    "repeat-owner":("expected slice<word>, found slice<owner>","""proc bad in view:slice<owner> count:word result?:Vector<word> ok = result err =
  call slice_repeat_word view count result ?
  return ok
end"""),
    "abandon-clones":("disposer","""proc bad in view:slice<Duty> scan:SliceClone<Duty>@view ok view err view
  drop scan
  return ok
end"""),
    "implicit-clone":("expected duty, found ref<duty>","""proc bad in view:slice<Duty> slot:SliceCloneSlot<Duty>@view item:ref<Duty> scan?:SliceClone<Duty>@view ok view item scan err view slot item
  call slice_clone_put<Duty> view slot item scan ?
  return ok
end"""),
}
diagnostics=[]
for label,(expected,source) in bad.items():
    path=out/(label+".vive")
    path.write_text('import std.owned_vector (Vector)\n'
                    'import std.slice_clone (SliceClone, SliceCloneSlot, slice_clone_next, slice_clone_put, slice_repeat_word)\n'
                    f'import "{duty}" (Duty)\n' + source + "\n")
    p=sp.run([bins/"vive","check",path],text=True,capture_output=True);(out/(label+".stderr")).write_text(p.stderr)
    diagnostics.append((label,p.returncode,expected,p.stderr))
assert all(rc!=0 and target in message.lower() for _,rc,target,message in diagnostics),diagnostics
q=dict(source=run("git","-C",core,"rev-parse","HEAD").strip(),mandatory_histories=len(trials),reference=len(refs),original_releases=releases,refusals=list(bad))
(out/"qualification.json").write_text(json.dumps(q,indent=2)+"\n");print(q)
