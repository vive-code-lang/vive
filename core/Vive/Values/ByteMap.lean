import Vive.Values.IR

/-! A map declaration defines an ordinary checked procedure. Its scalar loop
is compiled through the same instruction lowering as every other procedure. -/
namespace Vive.Values

def ByteLayout.parse : String → Result ByteLayout
  | "u8" => .ok .u8 | "u16le" => .ok .u16le | "u16be" => .ok .u16be
  | "u24le" => .ok .u24le | "u24be" => .ok .u24be
  | "u32le" => .ok .u32le | "u32be" => .ok .u32be
  | "u64le" => .ok .u64le | "u64be" => .ok .u64be
  | s => .error s!"unknown byte layout '{s}'"

def ByteLayout.shiftAt (layout : ByteLayout) (offset : Nat) :=
  8 * (if layout.bigEndian then layout.bytes - 1 - offset else offset)

/-- The minimum admissible host length, when it is representable. -/
def byteExtent? (stop : Nat) : Option UInt64 :=
  if stop < UInt64.size then some stop.toUInt64 else none

theorem byteExtent?_fits (stop : Nat) (len : UInt64) :
    (∃ word, byteExtent? stop = some word ∧ word ≤ len) ↔ stop ≤ len.toNat := by
  by_cases fits : stop < UInt64.size
  · simp [byteExtent?, fits, UInt64.le_iff_toNat_le, Nat.mod_eq_of_lt fits]
  · have outside : ¬ stop ≤ len.toNat := by
      exact fun inside => fits (Nat.lt_of_le_of_lt inside len.toNat_lt)
    simp [byteExtent?, fits, outside]

def ByteLayout.literalEnd? (layout : ByteLayout) (offset : UInt64) : Option UInt64 :=
  byteExtent? (offset.toNat + layout.bytes)

theorem ByteLayout.literalEnd?_fits (layout : ByteLayout) (offset len : UInt64) :
    (∃ stop, layout.literalEnd? offset = some stop ∧ stop ≤ len) ↔
      offset.toNat + layout.bytes ≤ len.toNat := byteExtent?_fits _ _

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
  -- A callee may update its word slot. Give each element its own copy.
  let invoke := if spec.capturesWord then
    ["set arg context", s!"call {spec.mapper} sample arg else refused"]
  else [s!"call {spec.mapper} sample else refused"]
  -- Keep the destination cursor increasing. The source index changes by whole elements.
  let (more, index) := if spec.reverseInput then
    ("eq count 0 -> done element", ["sub count count 1", s!"mul read count {spec.input.bytes}"])
  else ("lt read length -> element done", [])
  let blocks := [
    ("", [s!"bytes.len length {src}", s!"divmod count residue length {spec.input.bytes} else refused",
      "eq residue 0 else refused"] ++
      capacity ++ ["set read 0", "set written 0"]),
    ("loop", [more]),
    ("element", index ++ loadElement spec.input src ++ invoke ++ storeElement spec.output dst ++ ["jump loop"]),
    ("done", ["set out written", "return ok"]),
    ("refused", ["return err"])]
  let mut labels := []
  let mut body := #[]
  for (label, lines) in blocks do
    if !label.isEmpty then labels := (label, body.size) :: labels
    for line in lines do
      body := body.push { location, words := line.splitOn " " }
  let inputs := views ++ (if spec.capturesWord then [slot "context" .word true] else [])
  let names := inputs.map (·.name)
  let locals := ["length", "count", "residue", "read", "written", "sample", "byte"] ++
    (if spec.inPlace then [] else ["capacity"]) ++ (if spec.capturesWord then ["arg"] else [])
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
  let shape := if spec.capturesWord then "the element word and one captured word" else "one in-place word"
  unless d.args.length == (if spec.capturesWord then 2 else 1) do
    throw s!"map procedure '{d.name}' must accept {shape}"
  unless d.params.isEmpty && d.args.all (fun x => x.ty == .word && x.live &&
      d.yes.contains x.name && d.no.contains x.name) do
    throw s!"map procedure '{d.name}' must retain {shape} on both exits"

end Vive.Values
