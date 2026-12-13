import Vive.Core.ByteLayout
import Vive.Core.Check.ByteMap

/-! A map declaration defines an ordinary checked procedure. Its scalar loop
is compiled through the same instruction lowering as every other procedure. -/
namespace Vive.Core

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

/-- Only the loop’s call to the mapper receives the lexical grant. -/
def MapSpec.row (spec : MapSpec) (location : String) (words : List String) : Line :=
  let issuers := if words.head? == some "call" then (spec.issuer?.map some).toArray else #[]
  {location,content := .text words,issuers}

/-- Read one scalar using the byte order of its source layout. -/
def MapSpec.loadElement (layout : ByteLayout) (view : String) : List (List String) :=
  ["set", "sample", "0"] :: (List.range layout.bytes).flatMap fun i =>
    [["bytes.load", "byte", view, "read", "else", "refused"],
     ["shl", "byte", "byte", toString (layout.shiftAt i)],
     ["xor", "sample", "sample", "byte"], ["add", "read", "read", "1"]]

/-- Emit one checked scalar store in the output layout. -/
def MapSpec.storeElement (layout : ByteLayout) (view : String) : List (List String) :=
  let fits := if layout.bytes == 8 then [] else
    [["le", "sample", toString (2 ^ (8 * layout.bytes) - 1 : Nat), "else", "refused"]]
  fits ++ (List.range layout.bytes).flatMap fun i =>
    [["shr", "byte", "sample", toString (layout.shiftAt i)], ["and", "byte", "byte", "255"],
     ["bytes.store", view, "written", "byte", "else", "refused"], ["add", "written", "written", "1"]]

/-- The signature and optional canonical loop for a byte map. -/
def MapSpec.procedure (spec : MapSpec) (name origin location : String)
    (isPrivate emitBody : Bool) : Proc := Id.run do
  let slot := fun (name : String) (ty : Ty) (live : Bool) =>
    ({ name, ty, live, location := some location } : Slot)
  let (src, dst, views) := if spec.inPlace then
    ("plane", "plane", [slot "plane" .mutbytes true])
  else ("src", "dst", [slot "src" .bytes true, slot "dst" .mutbytes true])
  let inputs := views ++ spec.capture.toList.map (fun c => slot "context" c.ty true)
  let names := inputs.map (·.name)
  let declaration : Proc := {
    name, origin, location, isPrivate, params := [], labels := [], body := #[], locals := [],
    args := inputs ++ [slot "out" .word false], yes := names ++ ["out"], no := names,
    byteMap := some spec, spawn? := spec.spawn? }
  unless emitBody do return declaration
  let inputBytes := toString spec.input.bytes
  let outputBytes := toString spec.output.bytes
  let capacity := if spec.inPlace then [] else [
    ["bytes.len", "capacity", dst], ["divmod", "capacity", "residue", "capacity", outputBytes, "else", "refused"],
    ["le", "count", "capacity", "else", "refused"]]
  -- Programmatic map specifications supply the mapper spelling directly.
  let call := "call" :: (spec.mapper.splitOn " " ++ ["sample"])
  let invoke := match spec.capture with
    -- A callee may update its word slot. Give each element its own copy.
    | some .word => [["set", "arg", "context"], call ++ ["arg", "else", "refused"]]
    | some .bytes => [call ++ ["context", "else", "refused"]]
    | none => [call ++ ["else", "refused"]]
  -- Existing maps retain their scalar reference steps. In-place borrowed maps
  -- share a cursor, so the remaining-byte test proves both accesses fit.
  let borrowed := spec.capture == some .bytes
  let sharedCursor := borrowed && spec.inPlace
  let written := if sharedCursor then "read" else "written"
  let (loop, index) := if sharedCursor then
    ([["sub", "left", "length", "read"], ["lt", "left", inputBytes, "->", "done", "element"]], [])
  else if spec.reverseInput then
    ([["eq", "count", "0", "->", "done", "element"]],
     [["sub", "count", "count", "1"], ["mul", "read", "count", inputBytes]])
  else ([["lt", "read", "length", "->", "element", "done"]], [])
  let (load, store) := if borrowed then
    let advance := if sharedCursor then [] else [["add", "read", "read", inputBytes]]
    ([["bytes.read", "sample", src, "read", spec.input.spelling, "else", "refused"]] ++ advance,
     [["bytes.write", dst, written, spec.output.spelling, "sample", "else", "refused"],
      ["add", written, written, outputBytes]])
  else (MapSpec.loadElement spec.input src, MapSpec.storeElement spec.output dst)
  let blocks := [
    ("", [["bytes.len", "length", src], ["divmod", "count", "residue", "length", inputBytes, "else", "refused"],
      ["eq", "residue", "0", "else", "refused"]] ++
      capacity ++ [["set", "read", "0"], if sharedCursor then ["le", "read", "length", "else", "refused"]
                                        else ["set", "written", "0"]]),
    ("loop", loop),
    ("element", index ++ load ++ invoke ++ store ++ [["jump", "loop"]]),
    ("done", [["set", "out", written], ["return", "ok"]]),
    ("refused", [["return", "err"]])]
  let mut labels := []
  let mut body := #[]
  for (label, lines) in blocks do
    if !label.isEmpty then labels := (label, body.size) :: labels
    for words in lines do
      body := body.push (spec.row location words)
  let locals := ["length", "count", "residue", "read", if sharedCursor then "left" else "written", "sample"] ++
    (if borrowed then [] else ["byte"]) ++
    (if spec.inPlace then [] else ["capacity"]) ++ (if spec.capture == some .word then ["arg"] else [])
  return { declaration with labels := labels.reverse, body, locals := locals.map (fun n => slot n .word false) }

/-- Source signature whose canonical loop will be constructed by the checker. -/
def MapSpec.declaration (spec : MapSpec) (name origin location : String) (isPrivate : Bool) : Proc :=
  spec.procedure name origin location isPrivate false

def MapSpec.elaborate (spec : MapSpec) (name origin location : String) (isPrivate : Bool) : Proc :=
  spec.procedure name origin location isPrivate true

end Vive.Core
