import Vive.Values.Native
import Vive.Values.Run

open Vive.Values

/-- Exercise a worker whose caller supplies no byte-loan checks. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a scan source")
  let checked ← IO.ofExcept <| check (← readProgram path)
  let p ← IO.ofExcept <| lowerKeys checked "copy_slices"
  let layout ← IO.ofExcept <| Native.Layout.make p (p.procs.flatMap (·.decl.slots.map (·.ty)))
  let index := (p.procs.map (·.decl.name)).idxOf "copy_slices"
  let wrapper := String.intercalate "\n" [
    "bool vive_raw_copy(const uint8_t *src, size_t sn, uint8_t *dst, size_t dn, uint64_t n, uint64_t *out) {",
    "  vv_bytes s = {src, sn}; vv_mutbytes d = {dst, dn}; uint64_t j;",
    s!"  if (!vv_p_{index}(&s, &d, &n, &j)) return false;",
    "  *out = j; return true;", "}"]
  let lowering ← IO.ofExcept <| Native.Lowering.atLayout p layout {} {} false true false
  IO.print (← IO.ofExcept <| lowering.owningUnit "vive_raw_copy" wrapper)
