from itertools import product
from pathlib import Path
import json,os,subprocess as sp,sys
from model import model
here=Path(__file__).resolve().parent;core=here.parents[1];out,issuer=map(Path,sys.argv[1:]);out.mkdir()
bins=issuer/".lake/build/bin";src=here/"held.vive"
def run(*args,data=None):
    p=sp.run(args,input=data,capture_output=True,text=True)
    if p.returncode:raise RuntimeError((list(map(str,args)),p.returncode,p.stderr[-1200:]))
    return p.stdout
(out/"checked.stdout").write_text(run(bins/"vive","check",src))
(out/"unit.c").write_text(run(bins/"nativeC","export",src,"held_ranges","vive_ranges"))
host=out/"host.c";host.write_text((here/"host.c").read_text().replace('#include "observed.c"','#include "unit.c"')
    .replace("entered=inspected=moved=expected_success=0;","").replace('printf("%u %u %u %u|",entered,expected_success,moved,inspected);',""))
run(os.environ.get("CC","clang-18"),"-DAUDIT","-std=c11","-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all",
    "-I",issuer/"runtime","-I",out,"-I",here,host,"-o",out/"native")
cases=[(n,m,a,b,c,d,mode,same) for (n,m,a,b,c,d),mode,same in product(
    ((0,0,0,0,0,0),(4,4,1,3,0,2),(7,5,1,4,4,7),(7,7,4,7,0,3),(4,4,1,3,2,4),(4,4,1,5,0,4),(4,4,1,3,2,2)),range(2),range(2))]
trials=[(c,d) for c in cases for d in (-1,*range(model(c,"owner",-1)[0][2]+1))]
data="".join(" ".join(map(str,(*c,d)))+"\n" for c,d in trials);raw=run(out/"native",data=data)
(out/"cases.tsv").write_text(data);(out/"native.tsv").write_text(raw);refs=[];releases=0
for i,((c,d),line) in enumerate(zip(trials,raw.splitlines(),strict=True)):
    expected,events,_=model(c,"owner",d);ok,result,attempts,*found=line.split()
    assert tuple(map(int,(ok,result,attempts)))==expected and [tuple(map(int,e.split(","))) for e in found]==events,(c,d,line,expected,events)
    releases+=len(events)
    if d==-1 or i%19==0:
        flags=["--deny-allocation",str(d)] if d>=0 else []
        v=json.loads(run(bins/"nativeC","reference",src,"held_ranges",*map(str,c),*flags,"--fuel","3000000"))
        assert v==dict(status="ok" if expected[0] else "err",result=expected[1] if expected[0] else None);refs.append((c,d,v))
(out/"reference.json").write_text(json.dumps(refs)+"\n")
lib=("std.slice_range_transfer (vector_copy_within, vector_swap_disjoint_slices, vector_swap_with_slice)\n"
     "import std.owned_vector (Vector)")
negative={
    "same-owner":("duplicate slot in call","""pub proc bad(v:Vector<owner>, a:word, b:word, c:word, d:word) ok = err =
  call vector_swap_with_slice<owner> v a b v c d ?
  return ok
end"""),
    "live-slice":("live","""pub proc bad(v:Vector<word>, a:word, b:word, c:word, d:word) ok = err =
  locals part:slice<word>
  slice.open part v a b else refused
  call vector_swap_disjoint_slices<word> v a b c d else held
  drop part
  return ok
held:
  drop part
refused:
  return err
end"""),
    "copy-owner":("does not permit copying","""pub proc bad(v:Vector<owner>, a:word, b:word, d:word) ok = err =
  call vector_copy_within v a b d ?
  return ok
end"""),
}
for label,(expected,source) in negative.items():
    p=out/(label+".vive");p.write_text(f"import {lib}\n"+source+"\n")
    checked=sp.run([bins/"vive","check",p],text=True,capture_output=True);(out/(label+".stderr")).write_text(checked.stderr)
    assert checked.returncode!=0 and expected in checked.stderr.lower(),(label,checked.stderr)
q=dict(mandatory_histories=len(trials),original_releases=releases,reference=len(refs),refusals=list(negative))
(out/"qualification.json").write_text(json.dumps(q,indent=2)+"\n");print(q)
