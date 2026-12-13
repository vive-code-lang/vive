"""Exercise the exclusive byte descriptor at ordinary checked call boundaries."""
import json
from pathlib import Path
import subprocess
import sys

issuer, out = map(Path, sys.argv[1:])
out.mkdir()
bins = issuer / ".lake/build/bin"
header = """
opaque record Position anchored mutbytes x:word

proc make in data:mutbytes x:word pos?:Position@data ok data pos err data x
  pack pos x
  return ok
end
fn lend edit data:mutbytes edit pos:Position@data -> child:mutbytes@data
  with edit pos as x
    bytes.window child data x 1 ?

proc visit in data:mutbytes pos:Position@data ok = err =
  return ok
end
proc write_byte in data:mutbytes ok = err =
  bytes.store data 0 1 ?
  return ok
end
"""
cases = {
    "position-suspended": ("""pub proc subject in data:mutbytes pos:Position@data ok = err =
  locals child:mutbytes
  call lend data pos child ?
  call visit data pos ?
  bytes.store child 0 1 ?""", "has a live mutable window"),
    "new-position-with-child": ("""pub proc subject in data:mutbytes x:word child?:mutbytes@data pos?:Position@data ok data child pos err data x
  bytes.window child data 0 1 ?
  pack pos x""", "requires sole access to its descriptor"),
    "nested-return-alias": ("""pub proc subject in data:mutbytes a?:mutbytes@data b?:mutbytes@data ok = a b err =
  locals both:mutbytes
  bytes.window both data 0 2 ?
  bytes.window a both 0 1 ?
  bytes.window b both 0 1 else bad
  return ok
bad:
  fault""", "has a live mutable window"),
    "publish-suspended-result": ("""pub proc subject in data:mutbytes a?:mutbytes@data b?:bytes@data ok = a b err =
  bytes.window a data 0 1 ?
  bytes.window b a 0 1 else bad
  return ok
bad:
  fault""", "still borrows mutable result"),
    "direct-store": ("pub proc subject in data:mutbytes s:Position@data ok = err =\n  bytes.store data 0 1 ?", "has a live read span or reference"),
    "indirect-store": ("pub proc subject in data:mutbytes s:Position@data ok = err =\n  call write_byte data ?", "mutable byte call would bypass a live record position"),
    "other-descriptor": ("pub proc subject in a:mutbytes b:mutbytes s:Position@a ok = err =\n  call visit b s ?", "scoped record belongs to a different view"),
    "project-live": ("pub proc subject in a:mutbytes s:Position@a ok = err =\n  call visit a[0,1] s ?", "a scoped position requires its original byte view"),
    "project-return": ("pub proc subject in a:mutbytes x:word s?:Position@a ok a s err a x\n  call make a[0,1] x s ?", "a scoped position requires its original byte view"),
    "pack-second": ("pub proc subject in a:mutbytes s:Position@a x:word ok a s err =\n  locals other:Position@a\n  pack other x\n  drop other", "requires sole access to its descriptor"),
    "inject-second": ("""opaque variant Cursor anchored mutbytes = At x:word
pub proc subject in data:mutbytes held:Cursor@data x:word ok data held err =
  locals other:Cursor@data
  inject other At x
  drop other""", "requires sole access to its descriptor"),
    "call-second": ("pub proc subject in a:mutbytes s:Position@a x:word ok a s err =\n  locals other:Position@a\n  call make a x other ?\n  drop other", "mutable byte call would bypass a live record position"),
    "two-inputs": ("pub proc subject in a:mutbytes x:Position@a y:Position@a ok = err =",
        "simultaneously live mutable positions 'x' and 'y' share 'a' at entry"),
    "two-success": ("pub proc subject in a:mutbytes x?:Position@a y?:Position@a ok a x y err a",
        "simultaneously live mutable positions 'x' and 'y' share 'a' on success"),
    "two-refusals": ("pub proc subject in a:mutbytes x?:Position@a y?:Position@a ok a err a x y",
        "simultaneously live mutable positions 'x' and 'y' share 'a' on refusal"),
}
observed = {}
control = out / "separate-and-transfer.vive"
control.write_text(header + """
pub proc subject in a:mutbytes b:mutbytes x:Position@a y:Position@b z?:Position@a ok a b y z err a b x y
  call visit b y ?
  move x z
  return ok
end
""")
result = subprocess.run([bins/"vive", "check", control], check=True, capture_output=True, text=True)
for name, (body, reason) in cases.items():
    src = out / (name + ".vive")
    src.write_text(header + body + "\n  return ok\nend\n")
    for kind, argv in (("check", [bins/"vive", "check", src]),
                       ("export", [bins/"nativeC", "export", src, "subject", "rejected"])):
        p = subprocess.run(argv, capture_output=True, text=True)
        assert p.returncode == 1 and reason in p.stderr, (name, kind, p.returncode, p.stderr)
        observed[name+"/"+kind] = p.stderr.strip()
(out/"qualification.json").write_text(json.dumps(dict(control=result.stdout.strip(), rejected=observed), indent=2)+"\n")
print(result.stdout.strip(), len(observed), "checker/export rejections")
