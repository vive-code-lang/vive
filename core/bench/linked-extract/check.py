"""Compare lazy mutation, custody, partial consumption and allocation failures with Rust."""
import json
import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
issuer, out = map(Path, sys.argv[1:])
out.mkdir()
bins = issuer / ".lake/build/bin"
src = here / "held.vive"
forever = (1 << 64) - 1

def run(argv, stdin=None):
    p = subprocess.run(argv, input=stdin, text=True, capture_output=True)
    if p.returncode:
        raise RuntimeError((list(map(str, argv)), p.returncode, p.stdout[-350:], p.stderr[-2000:]))
    return p.stdout

def tape(rows):
    return "".join(" ".join(map(str, row))+"\n" for row in rows)

def unpack(line):
    left, right = line.split("|")
    return list(map(int, left.split())), [tuple(map(int, item.split(":"))) for item in right.split()]

rust = run([os.environ["RUSTC"], "--version"]).strip()
assert rust.startswith("rustc 1.88.0 ")
run([os.environ["RUSTC"], "--edition=2021", "-C", "opt-level=3", "-C", "panic=unwind",
     here/"stock.rs", "-o", out/"stock"])
checked = run([bins/"vive", "check", src]).strip()
(out/"unit.c").write_text(run([bins/"nativeC", "export", src, "extract_case", "vive_extract_case"]))
for name, flags in (("release", ["-O3"]), ("fatal", ["-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])):
    run([os.environ["CC"], *flags, "-std=c11", "-I", issuer/"runtime", "-I", out,
         here/"native.c", "-o", out/name])

cases = [(n, layout, mask, halt, limit)
         for n in (0,1,2,5,9,16) for layout in range(3) for mask in (0,1,85,170,255)
         for halt in sorted({0,n//2,n+1,forever}) for limit in sorted({0,1,2,n,forever})]

def native(rows, name):
    inp = tape(rows)
    normal = run([out/"release"], inp)
    assert normal == run([out/"fatal"], inp)
    (out/(name+"-inputs.tsv")).write_text(inp)
    (out/(name+"-outputs.tsv")).write_text(normal)
    return [unpack(line) for line in normal.splitlines()]

stock_trace = run([out/"stock"], tape(cases))
(out/"rust-output.tsv").write_text(stock_trace)
stock = [unpack(line) for line in stock_trace.splitlines()]
actual = native([(*case, -1) for case in cases], "normal")
fail_cases, fail_expected, references = [], [], []
panics = released = yielded = 0
for index, (case, oracle, row) in enumerate(zip(cases, stock, actual, strict=True)):
    n, layout, mask, halt, limit = case
    (stopped, *events), rust_drops = oracle
    (attempts, ok, *image), drops = row
    assert ok == 1 and events == image, (case, events, image)
    physical = sorted(k for k,_ in drops)
    assert len(set(physical)) == len(physical) == n+1 and physical[-1] == attempts-1
    identity = dict(zip(physical, [*range(1,n+1),60000], strict=True))
    assert [(identity[k], value) for k,value in drops] == rust_drops, (case, drops, rust_drops)
    released += len(drops)
    yielded += sum(event >> 16 == 2 for event in events)
    panics += stopped
    if index % 41 == 0 or case in ((5,1,85,2,forever),(5,2,255,forever,2)):
        references.append((*case,999,1,len(events),*events))
        for denial in range(attempts):
            fail_cases.append((*case,denial))
            if denial == physical[-1]:
                fail_expected.append((events[:events.index(3<<16)+1], drops[:-1]))
            else:
                made = [k for k in physical[:-1] if k < denial]
                order = []
                for k in made:
                    ticket = (k, identity[k])
                    if layout == 1 and (identity[k]-1) % 2 == 1:
                        order.insert(0,ticket)
                    else:
                        order.append(ticket)
                fail_expected.append(([],order))
denied = native(fail_cases, "denied")
for index, (case, row, expected) in enumerate(zip(fail_cases, denied, fail_expected, strict=True)):
    (attempts, ok, *image), drops = row
    assert ok == 0 and attempts == case[-1]+1 and (image,drops) == expected, (case,row,expected)
    if index % 9 == 0 or (image and index % 3 == 0):
        references.append((*case,0,len(image),*image))
(out/"reference.tsv").write_text(tape(references))
reference = run(["lean","--run",here/"Reference.lean",src,out/"reference.tsv"]).strip()

body = src.read_text().replace("../../std/linked_list.vive",os.path.relpath(here.parents[1]/"std/linked_list.vive", out))
refusals = {}
for name, text, reason in (
    ("lost-ticket", "import storage\nresource Ticket payload:owner\nproc extract_case in item:Ticket ok - err -\n  drop item\n  return ok\nend\n", "disposer"),
    ("borrowed-visit", body.replace("cur:ListCursor<Ticket> item:Ticket", "cur:ListCursor<Ticket> loan:ref<ListVisit<Ticket>> item:Ticket")
                          .replace("  call list_extract_take<Ticket> visit scan", "  ref.local loan visit\n  call list_extract_take<Ticket> visit scan"),
     "live read span or reference"),
):
    path = out/(name+".vive")
    path.write_text(text)
    for action, argv in (("check",[bins/"vive","check",path]),
                         ("export",[bins/"nativeC","export",path,"extract_case","vive_invalid"])):
        p = subprocess.run(argv,text=True,capture_output=True)
        assert p.returncode == 1 and reason in p.stderr, (name,action,p.stderr)
        refusals[name+"/"+action] = p.stderr.strip()
summary = dict(source=run(["git","-C",here,"rev-parse","HEAD"]).strip(),
               issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(), checked=checked,rust=rust,
               histories=len(cases), predicate_panics=panics, yielded=yielded,
               original_releases=released, allocation_denials=len(denied), reference=reference, refusals=refusals)
(out/"qualification.json").write_text(json.dumps(summary,indent=2)+"\n")
print(summary)
