"""Replay double-ended LinkedList::iter_mut against mandatory Vive elements."""
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys

from replay import reference, run, tape, unpack

here = Path(__file__).resolve().parent
core = here.parents[1]
issuer, out = map(Path, sys.argv[1:])
out.mkdir()
bins = issuer/".lake/build/bin"
source = out/"mutable.vive"
imports = ("import std.linked_list (ListIterMut, ListIterMutVisit, list_iter_mut, list_iter_mut_close, "
           "list_iter_mut_len, list_iter_mut_next, list_iter_mut_next_back, list_iter_mut_put)\n")
source.write_text(imports + (here/"held.vive").read_text() + "\n" + (here/"mut_walk.vive.in").read_text())
checked = run([bins/"vive","check",source]).strip()
(out/"unit.c").write_text(run([bins/"nativeC","export",source,"mut_iter_case","vive_list_mut_case"]))
for name, flags in (("release",["-O3"]),("fatal",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
    run([os.environ["CC"],*flags,"-std=c11","-DVIVE_OWNER_TRACE_CAPACITY=128",
         "-Dvive_extract_case=vive_list_mut_case","-I",issuer/"runtime","-I",out,here/"native.c","-o",out/name])
rust = run([os.environ["RUSTC"],"--version"]).strip()
assert rust.startswith("rustc 1.88.0 ")
run([os.environ["RUSTC"],"--edition=2021","-O",here/"mut_stock.rs","-o",out/"stock"])

def native(rows):
    inputs = tape(rows)
    normal = run([out/"release"],inputs)
    assert normal == run([out/"fatal"],inputs)
    return [unpack(line) for line in normal.splitlines()]

def check_residents(case, image, drops, base):
    n, _, _, replace, _ = case
    count = len(image)-n-1
    visited = [v & 65535 for v in image[:count]]
    assert image[count] == (2 << 16) | count
    residents = [(tag & 65535) for tag in image[count+1:]]
    assert [tag for _,tag in drops[len(drops)-n:]] == residents
    if not replace:
        assert [i for i,_ in drops] == [i for i,_ in base]
        return []
    ids = {tag: i for i,tag in base}
    assert drops[:count] == [(ids[tag],tag) for tag in visited]
    final = drops[count:]
    assert [tag for _,tag in final] == [tag for _,tag in base]
    final_ids = {tag:i for i,tag in final}
    newer = [final_ids[tag] for tag in visited]
    assert len(set(newer)) == count and set(newer).isdisjoint(ids.values())
    assert all(ids[tag] == i for i,tag in final if tag not in set(visited))
    return newer

maximum = (1 << 64)-1
shapes = list(product((0,1,2,5,9,16,31,37),range(3)))
cases = [(n,layout,mask,replace,limit) for n,layout in shapes
         for mask,replace in product((0,maximum,0x5555555555555555,0xa536),range(2))
         for limit in sorted({0,1,n//2,n,maximum})]
baselines = dict(zip(shapes,native([(*s,0,0,0,-1) for s in shapes]),strict=True))
refs = []
results = dict(histories=0,original_residents=0,replacements=0,refused_replacements=0,setup_denials=0)
with (out/"histories.tsv").open("w") as raw:
    for start in range(0,len(cases),64):
        batch = cases[start:start+64]
        stock = run([out/"stock"],tape(batch)).splitlines()
        actual = native([(*c,-1) for c in batch])
        for j,(case,expected,(frame,drops)) in enumerate(zip(batch,stock,actual,strict=True),start):
            calls,ok,*image = frame
            assert ok and image == list(map(int,expected.split())),(case,frame,expected)
            base = baselines[case[:2]]
            ids = check_residents(case,image,drops,base[1])
            assert calls == base[0][0]+len(ids)
            results["histories"] += 1
            results["original_residents"] += case[0]
            results["replacements"] += len(ids)
            print(*case,-1,*frame,drops,file=raw)
            if case[0] <= 16 and j%19 == 0:
                refs.append((*case,999,ok,len(image),*image))
    for n,layout in shapes:
        if n not in (0,1,5,16): continue
        base_frame,original = baselines[n,layout]
        for denied,(frame,drops) in enumerate(native([(n,layout,0,1,maximum,i) for i in range(base_frame[0])])):
            assert frame == [denied+1,0] and sorted(drops) == sorted(e for e in original if e[0]<denied)
            results["setup_denials"] += 1
            if denied == 0 or denied == base_frame[0]-1:
                refs.append((n,layout,0,1,maximum,denied,0,0))
        for mask in (0,maximum,0xa536):
            case=(n,layout,mask,1,maximum)
            (frame,drops),=native([(*case,-1)])
            ids=check_residents(case,frame[2:],drops,original)
            failed=native([(*case,i) for i in ids])
            stopped=native([(*case[:4],j,-1) for j in range(len(ids))])
            for j,((frame,events),(prefix,prefix_events)) in enumerate(zip(failed,stopped,strict=True)):
                assert frame[1:] == prefix[1:] and events == prefix_events and frame[1]
                check_residents(case,frame[2:],events,original)
                results["refused_replacements"]+=1
                print(*case,ids[j],*frame,events,file=raw)
                if n==5 and j in (0,4):
                    refs.append((*case,ids[j],1,len(frame)-2,*frame[2:]))
results["reference"] = reference(issuer, source, "mut_iter_case", out, refs)
borrowed = """proc bad in list:LinkedList<word> iter?:ListIterMut<word> ok iter err list
  locals loan:ref<LinkedList<word>>
  ref.local loan list
  call list_iter_mut<word> list iter ?
  drop loan
  return ok
end
"""
rejects=[
    ("unsettled","proc bad in held:ListIterMutVisit<owner> ok - err -\n  drop held\n  return ok\nend\n","no implicit disposer"),
    ("reuse","proc bad in iter:ListIterMut<owner> ok = err =\n  locals h:ListIterMutVisit<owner> v:owner h2:ListIterMutVisit<owner> v2:owner\n  call list_iter_mut_next<owner> iter h v else empty\n  call list_iter_mut_next_back<owner> iter h2 v2 -> lost lost\nlost:\n  fault\nempty:\n  return err\nend\n","not definitely live"),
    ("borrow", borrowed, "live read span or reference")]
for name,body,reason in rejects:
    path=out/(name+".vive")
    path.write_text(imports + "import std.linked_list (LinkedList)\n" + body)
    for tool,args in ((bins/"vive",["check",path]),(bins/"nativeC",["export",path,"bad","bad"])):
        result=subprocess.run([tool,*args],capture_output=True,text=True)
        assert result.returncode and reason in result.stderr.partition(": ")[2],(name,result.stderr)
        (out/(name+"-"+tool.name+".stderr")).write_text(result.stderr)
results.update(source=run(["git","-C",core,"rev-parse","HEAD"]).strip(),
               issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
               rust=rust,checked=checked,rejected_sources=len(rejects))
(out/"qualification.json").write_text(json.dumps(results,indent=2)+"\n")
print(results)
