"""Type boundaries of a live heap predicate borrow and its owning cursor."""
from pathlib import Path
import subprocess as sp
import tempfile

CORE = Path(__file__).resolve().parents[2]
CASES = {
    "drop cursor": ("no implicit disposer", """pub fn bad(take s:HeapRetain<word>)
  drop s
"""),
    "forge scan": ("private to its module", """pub fn bad(take v:Vector<word>, l dirty:word) -> s:HeapRetain<word>
  pack s v l dirty
"""),
    "discard mandatory": ("no implicit disposer", """resource Duty order tag:word
pub fn bad(edit s:HeapRetain<Duty>)
  heap_retain_discard(edit s)?
"""),
    "remove during predicate": ("live read span or reference", """pub fn bad(edit s:HeapRetain<word>) -> x:word
  view := &s
  using item := heap_retain_item(view)?
  return heap_retain_remove(edit s)?
"""),
}

with tempfile.TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    for name,(diagnostic,body) in CASES.items():
        f = tmp/"bad.vive"
        f.write_text("import std.binary_heap (HeapRetain, heap_retain_discard, heap_retain_item, heap_retain_remove)\n"
                     "import std.vector_storage (Vector)\n" + body)
        r = sp.run([CORE/".lake/build/bin/vive","check",f],capture_output=True,text=True)
        assert r.returncode==1 and diagnostic in r.stderr,(name,r.stderr)
        print(name,r.stderr.strip())
