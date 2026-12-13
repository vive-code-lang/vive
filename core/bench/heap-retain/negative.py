"""Type boundaries of a live heap predicate borrow and its owning cursor."""
from pathlib import Path
import subprocess as sp
import tempfile

CORE = Path(__file__).resolve().parents[2]
CASES = {
    "drop cursor": ("no implicit disposer", """pub proc bad(s:HeapRetain<word>) ok - err -
  drop s
  return ok"""),
    "forge scan": ("private to its module", """pub proc bad(v:Vector<word>, l:word, dirty:word, s?:HeapRetain<word>) ok s err =
  pack s v l dirty
  return ok"""),
    "discard mandatory": ("no implicit disposer", """resource Duty order tag:word
pub proc bad(s:HeapRetain<Duty>) ok = err =
  call heap_retain_discard<Duty> s ?
  return ok"""),
    "remove during predicate": ("live read span or reference", """pub proc bad(s:HeapRetain<word>, x?:word) ok s x err s
  locals r:ref<HeapRetain<word>> item:ref<word>
  ref.local r s
  call heap_retain_item<word> r item -> ready empty
ready:
  drop r
  call heap_retain_remove<word> s x -> success fail
success:
  drop item
  return ok
fail:
  drop item
  return err
empty:
  drop r
  return err"""),
}
with tempfile.TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    for name,(diagnostic,body) in CASES.items():
        f = tmp/"bad.vive"
        f.write_text("import std.binary_heap (HeapRetain, heap_retain_discard, heap_retain_item, heap_retain_remove)\n"
                     "import std.owned_vector (Vector)\n" + body + "\nend\n")
        r = sp.run([CORE/".lake/build/bin/vive","check",f],capture_output=True,text=True)
        assert r.returncode==1 and diagnostic in r.stderr,(name,r.stderr)
        print(name,r.stderr.strip())
