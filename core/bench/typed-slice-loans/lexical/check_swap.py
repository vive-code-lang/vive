"""Replay checked child swaps with original owning values and Rust 1.88 slices."""
import argparse
import json
import os
from itertools import product
from pathlib import Path
import subprocess

here = Path(__file__).resolve().parent
core = here.parents[2]
bins = core / ".lake/build/bin"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("out", type=Path)
mode=parser.add_mutually_exclusive_group()
mode.add_argument("--range", action="store_true", help="Reverse an interval of the original buffer.")
mode.add_argument("--nested", action="store_true", help="Split and rotate a child of either outer half.")
options = parser.parse_args()
out = options.out
operation = "nested" if options.nested else "reverse" if options.range else "swap"
entry = operation + "_witness"
out.mkdir()

def run(argv, data=None):
    p = subprocess.run(argv, input=data, text=True, capture_output=True)
    if p.returncode:
        raise RuntimeError((list(map(str,argv)),p.returncode,p.stderr[-1800:]))
    return p.stdout

def encode(rows):
    return "".join(" ".join(map(str,row))+"\n" for row in rows)

source = out / "witness.vive"
base = here.parent / "witness.vive"
owned = os.path.relpath(here.parent / "owned_halves.vive", out)
body = base.read_text().replace('"owned_halves.vive"', f'"{owned}"')
if options.nested:
    fixture=(here/"swap_witness.vive.in").read_text().replace("swap_witness",entry).replace("mutate_halves","nested_halves")
else:
    fixture=(here/(entry+".vive.in")).read_text()
if not options.range:
    module, role = ("nested_splits", "nested_halves") if options.nested else ("swaps", "mutate_halves")
    selected = os.path.relpath(here / (module + ".vive"), out)
    body = f'import "{selected}" ({role})\n' + body
source.write_text(body + "\n" + fixture)
front = run([bins/"vive","check",source]).strip()
negative = here / ("borrowed_reverse.vive" if options.range else "shared_swap.vive")
diagnostic = "has a live read span or reference" if options.range else "expected an exclusive slice parameter"
if options.nested:
    negative=here/"nested_alias.vive"
    diagnostic="cannot lend the same exclusive child"
rejected = {}
for name, args in (("check", [bins/"vive","check",negative]),
                   ("export", [bins/"nativeC","export",negative,"wrong_" + operation,"rejected"])):
    proc = subprocess.run(args, text=True, capture_output=True)
    assert proc.returncode == 1 and diagnostic in proc.stderr, (negative,proc.stderr)
    rejected[name] = proc.stderr.strip()
(out/"rejections.json").write_text(json.dumps(rejected,indent=2)+"\n")
(out/"unit.c").write_text(run([bins/"nativeC","export",source,entry,"vive_shift"]))
run([os.environ["CC"],"-O2","-std=c11","-fsanitize=address,undefined","-fno-sanitize-recover=all",
    "-I",core/"runtime","-I",out,core/"bench/vector-shifts/audit.c","-o",out/"fatal"])
if options.nested:
    run([os.environ["CC"],"-O3","-march=x86-64-v3","-std=c11","-I",core/"runtime","-I",out,
         core/"bench/vector-shifts/audit.c","-o",out/"release"])
rust = os.environ["RUSTC"]
version = run([rust,"--version"]).strip()
assert version.startswith("rustc 1.88.0 ")
run([rust,"--edition=2021","-O",here/"swap_stock.rs","-o",out/"stock"])
maximum = (1<<64)-1
if options.range:
    positions = (0,1,2,3,4,5,maximum-1,maximum)
    cases = [(first,count,0,ordinal) for first,count,ordinal in product(positions,positions,range(5))]
else:
    indices=(0,1,2,3,4,5,maximum) if options.nested else (0,1,3,4,maximum)
    cases = [(cut,i,j,8*mode+ordinal) for cut,i,j,mode,ordinal in
             product((0,1,2,3,4,5,maximum),indices,indices,range(14 if options.nested else 4),range(5))]
stock = run([out/"stock",operation], encode(cases)).splitlines()
native = run([out/"fatal"], encode([(*c,-1) for c in cases])).splitlines()
if options.nested:
    assert native==run([out/"release"],encode([(*c,-1) for c in cases])).splitlines()
(out/"cases.tsv").write_text(encode(cases))
(out/"stock.tsv").write_text("\n".join(stock)+"\n")
(out/"native.tsv").write_text("\n".join(native)+"\n")

def events(fields):
    return [tuple(map(int,x.split(","))) for x in fields]

for case, rust_row, native_row in zip(cases,stock,native,strict=True):
    value,*tags = map(int,rust_row.split())
    ok,observed,allocs,*freed = native_row.split()
    assert (int(ok),int(observed),int(allocs)) == (1,value,5), (case,rust_row,native_row)
    thawed=events(freed)
    assert [(i,tag) for i,_size,tag in thawed] == [(tag//11,tag) for tag in reversed(tags)], (case,native_row)

probe = (1,2,0,4) if options.range else (2,0,1,24)
if options.nested:
    probe=(2,1,0,4)
denials=run([out/"fatal"],encode([(*probe,i) for i in range(6)])).splitlines()
for deny,line in enumerate(denials[:5]):
    ok,result,count,*freed=line.split()
    assert (int(ok),int(result),int(count)) == (0,0,deny+1)
    assert [tag for _,_,tag in events(freed)] == [11*x for x in range(deny-1,0,-1)]
assert denials[5] == native[cases.index(probe)]
(out/"denials.tsv").write_text("\n".join(denials)+"\n")
reference=[]
if options.nested:
    refs=[(*cases[k],int(stock[k].split()[0])) for k in range(0,len(cases),79)]
    (out/"reference-input.tsv").write_text(encode(refs))
    run(["lean","--run",here/"NestedReference.lean",source,out/"reference-input.tsv"])
    reference=refs
else:
    for idx in range(0,len(cases),9 if options.range else 79):
        case=cases[idx]
        result=json.loads(run([bins/"nativeC","reference",source,entry,*map(str,case)]))
        assert result == {"status":"ok","result":int(stock[idx].split()[0])}, (case,result)
        reference.append({"case":case,"result":result})
(out/"reference.json").write_text(json.dumps(reference,indent=2)+"\n")
summary=dict(source=run(["git","-C",core,"rev-parse","HEAD"]).strip(), rust=version, frontend=front,
    histories=len(cases), references=len(reference), original_releases=4*len(cases), setup_refusals=5)
(out/"qualification.json").write_text(json.dumps(summary,indent=2)+"\n")
print(summary)
