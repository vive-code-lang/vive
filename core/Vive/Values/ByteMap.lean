import Vive.Values.IR

/-! A map declaration defines an ordinary checked procedure. Its scalar loop
is the reference operation for both execution and native lowering. -/
namespace Vive.Values

def ByteLayout.parse : String → Result ByteLayout
  | "u8" => .ok .u8 | "u16le" => .ok .u16le | "u16be" => .ok .u16be
  | "u32le" => .ok .u32le | "u32be" => .ok .u32be
  | "u64le" => .ok .u64le | "u64be" => .ok .u64be
  | s => .error s!"unknown byte layout '{s}'"

def ByteLayout.shiftAt (layout : ByteLayout) (offset : Nat) :=
  8 * (if layout.bigEndian then layout.bytes - 1 - offset else offset)

private def loadElement (layout : ByteLayout) : List String :=
  "set sample 0" :: (List.range layout.bytes).flatMap fun i =>
    ["bytes.load byte src read else refused", s!"shl byte byte {layout.shiftAt i}",
     "xor sample sample byte", "add read read 1"]

private def storeElement (layout : ByteLayout) : List String :=
  let fits := if layout.bytes == 8 then [] else [s!"le sample {2 ^ (8 * layout.bytes) - 1} else refused"]
  fits ++ (List.range layout.bytes).flatMap fun i =>
    [s!"shr byte sample {layout.shiftAt i}", "and byte byte 255",
     "bytes.store dst written byte else refused", "add written written 1"]

def MapSpec.elaborate (spec : MapSpec) (name origin location : String) (isPrivate : Bool) : Proc := Id.run do
  let blocks := [
    ("", ["bytes.len length src", "bytes.len capacity dst",
          s!"and residue length {spec.input.bytes - 1}", "eq residue 0 else refused",
          s!"shr count length {Nat.log2 spec.input.bytes}",
          s!"shr capacity capacity {Nat.log2 spec.output.bytes}", "le count capacity else refused",
          "set read 0", "set written 0"]),
    ("loop", ["lt read length -> element done"]),
    ("element", loadElement spec.input ++ [s!"call {spec.mapper} sample else refused"] ++
                storeElement spec.output ++ ["jump loop"]),
    ("done", ["set out written", "return ok"]),
    ("refused", ["return err"])]
  let mut labels := []
  let mut body := #[]
  for (label, lines) in blocks do
    if !label.isEmpty then labels := (label, body.size) :: labels
    for line in lines do
      body := body.push { location, words := line.splitOn " " }
  let slot := fun (name : String) (ty : Ty) (live : Bool) =>
    ({ name, ty, live, location := some location } : Slot)
  let locals := ["length", "capacity", "residue", "count", "read", "written", "sample", "byte"]
  return {
    name, origin, location, isPrivate, params := [], labels := labels.reverse, body,
    args := [slot "src" .bytes true, slot "dst" .mutbytes true, slot "out" .word false],
    locals := locals.map (fun n => slot n .word false), yes := ["src", "dst", "out"], no := ["src", "dst"],
    byteMap := some spec }

/-- Only the scalar's interface is constrained. A mapper can allocate, refuse,
    or fault under ordinary checked call semantics. -/
def MapSpec.checkMapper (spec : MapSpec) (p : Program) : Result Unit := do
  let some d := p.procs.find? (·.name == spec.mapper) | throw s!"unknown map procedure '{spec.mapper}'"
  let [x] := d.args | throw s!"map procedure '{d.name}' must accept one in-place word"
  unless d.params.isEmpty && x.ty == .word && x.live && d.yes == [x.name] && d.no == [x.name] do
    throw s!"map procedure '{d.name}' must retain one in-place word on both exits"

end Vive.Values
