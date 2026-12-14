"""Compare a checked sparse move with Rust ownership transfers and each original allocation."""
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[2]))
from core.bench.host_oracle import check_word_images, word_view
from core.tests.integration.reference_cases import Call, check_calls

issuer, out = map(Path, sys.argv[1:])
out.mkdir()
bins = issuer / ".lake/build/bin"
maximum = (1 << 64) - 1

def run(args, data=None):
    result = subprocess.run(args, input=data, capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError((list(map(str,args)), result.returncode, result.stderr[-1400:]))
    return result.stdout

def tape(rows):
    return "".join(" ".join(map(str,row))+"\n" for row in rows)

src = here/"trace.vive"
checked = run([bins/"vive","check",src]).strip()
(out/"unit.c").write_text(run([bins/"nativeC","export",src,"shift_trace","vive_shift"]))
rust = run([os.environ["RUSTC"],"--version"]).strip()
assert rust.startswith("rustc 1.88.0 ")
run([os.environ["RUSTC"],"--edition=2021","-O",here/"stock.rs","-o",out/"stock"])
for name, options in (("release",["-O3"]),("sanitized",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
    run([os.environ["CC"],*options,"-std=c11","-I",issuer/"runtime","-I",out,here/"native.c","-o",out/name])

def replay(name, rows):
    feed=tape(rows)
    release=run([out/"release"],feed)
    assert run([out/"sanitized"],feed) == release
    (out/(name+".tsv")).write_text(release)
    return release.splitlines()

def parts(line):
    data, events = line.split("|")
    ok, result, attempts, *items = map(int,data.split())
    return ok, result, attempts, items, [tuple(map(int,event.split(":"))) for event in events.split()]

cases=[]
for cap in range(6):
    bounds=[*range(cap+2),maximum]
    cases.extend((cap,mask,first,stop,dest) for mask,first,stop,dest in product(range(1<<cap),bounds,bounds,bounds))
stock=run([out/"stock"],tape(cases))
(out/"stock.tsv").write_text(stock)
refs=[]; denials=[]; accepted=overlapping=tracked=0
for index,(case,oracle,line) in enumerate(zip(cases,stock.splitlines(),replay("native",[(*c,-1) for c in cases]),strict=True)):
    cap,mask,first,stop,dest=case
    ok,result,attempts,items,events=parts(line)
    assert ok and [result,*items]==list(map(int,oracle.split())),(case,line,oracle)
    original=[i+1 for i in range(cap) if mask & (1<<i)]
    assert attempts==(cap!=0)+len(original),(case,attempts)
    identity={tag:i+1 for i,tag in enumerate(original)}
    assert events==[(identity[tag],tag) for tag in items if tag],(case,line)
    tracked+=len(events); accepted+=result&1
    overlaps=bool(result&1 and first!=dest and first<dest+stop-first and dest<stop)
    overlapping+=overlaps
    assert len(items) == cap
    refs.append((case, result, items))
    if index%1531==0 or (cap==4 and mask==15 and first==0 and dest==1 and stop in (0,1,3,4)):
        denials.extend((*case,deny) for deny in range(attempts))
failed = []
for row,line in zip(denials,replay("denied",denials),strict=True):
    cap,mask,_,_,_,deny=row
    ok,result,attempts,_,events=parts(line)
    tags=[i+1 for i in range(cap) if mask & (1<<i)]
    assert not ok and result==maximum and attempts==deny+1
    assert events==[(i+1,tag) for i,tag in enumerate(tags) if i+1<deny],(row,line)
    tracked+=len(events)
    dst, image = word_view([], cap)
    failed.append(Call("shift_trace", (dst,*row[:-1]), None, after=image, fuel=100_000, deny=deny, attempts=attempts))
check_calls(src, failed, issuer)
count = check_word_images(issuer, src, "shift_trace", out, refs, fuel=100_000)
reference = f"{count} Reference shapes, {len(failed)} refused setups and balanced mandatory owners"
errors={}
for name,body,reason in (
    ("borrow", """pub fn bad(edit cells:slots<word>)
  let loan:&word
  slots.borrow loan cells 0 ?
  using loan
  slots.move_within cells 0 1 1 ?
""", "live read span or reference"),
    ("buffer", """pub fn bad(edit cells:buffer<word>)
  slots.move_within cells 0 1 1 ?
""", "not indexed storage"),
):
    path = out / (name+".vive")
    path.write_text(body)
    for tool,argv in (("check",[bins/"vive","check",path]),("export",[bins/"nativeC","export",path,"bad","vive_bad"])):
        result=subprocess.run(argv,text=True,capture_output=True)
        assert result.returncode==1 and reason in result.stderr,(name,tool,result.stderr)
        errors[name+"/"+tool]=result.stderr.strip()
summary=dict(source=run(["git","-C",here,"rev-parse","HEAD"]).strip(),issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
             rust=rust,checked=checked,cases=len(cases),accepted=accepted,refused=len(cases)-accepted,
             accepted_overlap=overlapping,denied=len(denials),tracked_releases=tracked,reference=reference,errors=errors)
(out/"qualification.json").write_text(json.dumps(summary,indent=2)+"\n")
print(summary,flush=True)
