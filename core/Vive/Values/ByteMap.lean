import Vive.Values.ByteLayout

/-! A map declaration defines an ordinary checked procedure. Its scalar loop
is compiled through the same instruction lowering as every other procedure. -/
namespace Vive.Values

/-- Under the map's complete-range preflight, the reversed source element is
    the forward index's mirror and all its bytes lie inside the input. -/
theorem reverseElementBounds {i count width len : Nat} (inside : i < count)
    (fits : count * width ≤ len) :
    count - 1 - i + i + 1 = count ∧ (count - 1 - i) * width + width ≤ len := by
  have h : count - 1 - i + 1 ≤ count := by omega
  refine ⟨by omega, ?_⟩
  calc
    (count - 1 - i) * width + width = (count - 1 - i + 1) * width := by simp [Nat.add_mul]
    _ ≤ count * width := Nat.mul_le_mul_right width h
    _ ≤ len := fits

private def loadElement (layout : ByteLayout) (view : String) : List String :=
  "set sample 0" :: (List.range layout.bytes).flatMap fun i =>
    [s!"bytes.load byte {view} read else refused", s!"shl byte byte {layout.shiftAt i}",
     "xor sample sample byte", "add read read 1"]

private def storeElement (layout : ByteLayout) (view : String) : List String :=
  let fits := if layout.bytes == 8 then [] else [s!"le sample {2 ^ (8 * layout.bytes) - 1} else refused"]
  fits ++ (List.range layout.bytes).flatMap fun i =>
    [s!"shr byte sample {layout.shiftAt i}", "and byte byte 255",
     s!"bytes.store {view} written byte else refused", "add written written 1"]

def MapSpec.elaborate (spec : MapSpec) (name origin location : String) (isPrivate : Bool) : Proc := Id.run do
  let slot := fun (name : String) (ty : Ty) (live : Bool) =>
    ({ name, ty, live, location := some location } : Slot)
  let (src, dst, views) := if spec.inPlace then
    ("plane", "plane", [slot "plane" .mutbytes true])
  else ("src", "dst", [slot "src" .bytes true, slot "dst" .mutbytes true])
  let capacity := if spec.inPlace then [] else [
    s!"bytes.len capacity {dst}", s!"divmod capacity residue capacity {spec.output.bytes} else refused",
    "le count capacity else refused"]
  let invoke := match spec.capture with
    -- A callee may update its word slot. Give each element its own copy.
    | some .word => ["set arg context", s!"call {spec.mapper} sample arg else refused"]
    | some .bytes => [s!"call {spec.mapper} sample context else refused"]
    | none => [s!"call {spec.mapper} sample else refused"]
  -- Existing maps retain their scalar reference steps. In-place borrowed maps
  -- share a cursor, so the remaining-byte test proves both accesses fit.
  let borrowed := spec.capture == some .bytes
  let sharedCursor := borrowed && spec.inPlace
  let written := if sharedCursor then "read" else "written"
  let (loop, index) := if sharedCursor then
    (["sub left length read", s!"lt left {spec.input.bytes} -> done element"], [])
  else if spec.reverseInput then
    (["eq count 0 -> done element"], ["sub count count 1", s!"mul read count {spec.input.bytes}"])
  else (["lt read length -> element done"], [])
  let (load, store) := if borrowed then
    let advance := if sharedCursor then [] else [s!"add read read {spec.input.bytes}"]
    ([s!"bytes.read sample {src} read {spec.input.spelling} else refused"] ++ advance,
     [s!"bytes.write {dst} {written} {spec.output.spelling} sample else refused",
      s!"add {written} {written} {spec.output.bytes}"])
  else (loadElement spec.input src, storeElement spec.output dst)
  let blocks := [
    ("", [s!"bytes.len length {src}", s!"divmod count residue length {spec.input.bytes} else refused",
      "eq residue 0 else refused"] ++
      capacity ++ ["set read 0", if sharedCursor then "le read length else refused" else "set written 0"]),
    ("loop", loop),
    ("element", index ++ load ++ invoke ++ store ++ ["jump loop"]),
    ("done", [s!"set out {written}", "return ok"]),
    ("refused", ["return err"])]
  let mut labels := []
  let mut body := #[]
  for (label, lines) in blocks do
    if !label.isEmpty then labels := (label, body.size) :: labels
    for line in lines do
      body := body.push { location, words := line.splitOn " " }
  let inputs := views ++ spec.capture.toList.map (fun c => slot "context" c.ty true)
  let names := inputs.map (·.name)
  let locals := ["length", "count", "residue", "read", if sharedCursor then "left" else "written", "sample"] ++
    (if borrowed then [] else ["byte"]) ++
    (if spec.inPlace then [] else ["capacity"]) ++ (if spec.capture == some .word then ["arg"] else [])
  return {
    name, origin, location, isPrivate, params := [], labels := labels.reverse, body,
    args := inputs ++ [slot "out" .word false],
    locals := locals.map (fun n => slot n .word false), yes := names ++ ["out"], no := names,
    byteMap := some spec }

/-- Only the scalar's interface is constrained. A mapper can allocate, refuse,
    or fault under ordinary checked call semantics. -/
def MapSpec.checkMapper (spec : MapSpec) (p : Program) : Result Unit := do
  if spec.reverseInput && spec.inPlace then
    throw "reverse map requires a separate, disjoint destination"
  let some d := p.procs.find? (·.name == spec.mapper) | throw s!"unknown map procedure '{spec.mapper}'"
  let shape := match spec.capture with
    | none => "one in-place word"
    | some .word => "the element word and one captured word"
    | some .bytes => "the element word and one read-only byte view"
  let types := Ty.word :: spec.capture.toList.map MapCapture.ty
  unless d.args.length == types.length do
    throw s!"map procedure '{d.name}' must accept {shape}"
  unless d.params.isEmpty && d.args.map (·.ty) == types && d.args.all (fun x => x.live &&
      d.yes.contains x.name && d.no.contains x.name) do
    throw s!"map procedure '{d.name}' must retain {shape} on both exits"

end Vive.Values
