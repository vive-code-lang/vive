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
  refine ⟨by omega,?_⟩
  rw [←Nat.succ_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right width (by omega)) fits

/-- Only the loop’s call to the mapper receives the lexical grant. -/
def MapSpec.row (spec : MapSpec) (location : String) (words : List String) : Line :=
  let issuers := if words.head? == some "call" then (spec.issuer?.map some).toArray else #[]
  {location,content := .text words,issuers}

/-- Append the source rows and record each named block’s starting index. -/
def MapSpec.assemble (spec : MapSpec) (location : String) (blocks : List (String × List (List String))) :
    Array Line × List (String × Nat) :=
  blocks.foldl (init := (#[],[])) fun (body,labels) (label,lines) =>
    let labels := if label.isEmpty then labels else (label,body.size) :: labels
    (lines.foldl (fun acc words => acc.push (spec.row location words)) body,labels)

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
  let checked := fun words => words ++ ["else", "refused"]
  let cells := fun view size width out =>
    [["bytes.len", size, view], checked ["divmod", out, "residue", size, width]]
  let source := cells src "length" inputBytes "count" ++ [checked ["eq", "residue", "0"]]
  let capacity := if spec.inPlace then [] else
    if spec.input.bytes == spec.output.bytes then [["bytes.len","left",dst], checked ["le","length","left"]]
    else cells dst "left" outputBytes "left" ++ [checked ["le", "count", "left"]]
  -- A word capture may be updated by the mapper. Reload it for each element.
  let (prepare, extra) := match spec.capture with
    | some .word => ([["set", "arg", "context"]], ["arg"])
    | some .bytes => ([], ["context"])
    | none => ([], [])
  let invoke := prepare ++ [checked ("call" :: spec.mapper.splitOn " " ++ "sample" :: extra)]
  -- In-place maps with a byte capture share a cursor. Their
  -- remaining-byte test proves both accesses fit.
  let sharedCursor := spec.capture == some .bytes && spec.inPlace
  let written := if sharedCursor then "read" else "written"
  let (loop, index) := if sharedCursor then
    ([["sub", "left", "length", "read"], ["lt", "left", inputBytes, "->", "done", "element"]], [])
  else if spec.reverseInput then
    -- Reuse the capacity slot for a countdown initialized from the checked count.
    ([["eq", "left", "0", "->", "done", "element"]],
     [["sub", "left", "left", "1"], ["mul", "read", "left", inputBytes]])
  else ([["lt", "read", "length", "->", "element", "done"]], [])
  let advance := if sharedCursor || spec.reverseInput then [] else [["add", "read", "read", inputBytes]]
  let load := [checked ["bytes.read", "sample", src, "read", spec.input.spelling]] ++ advance
  let store := [checked ["bytes.write", dst, written, spec.output.spelling, "sample"],
    ["add", written, written, outputBytes]]
  let blocks := [
    ("", source ++ capacity ++ [if spec.reverseInput then ["set", "left", "count"] else ["set", "read", "0"],
        if sharedCursor then checked ["le", "read", "length"] else ["set", "written", "0"]]),
    ("loop", loop),
    ("element", index ++ load ++ invoke ++ store ++ [["jump", "loop"]]),
    ("done", [["set", "out", written], ["return", "ok"]]),
    ("refused", [["return", "err"]])]
  let code := spec.assemble location blocks
  -- The loop variables stay consecutive even when preflight results are dead.
  let locals := ["length", "read", if sharedCursor then "left" else "written", "sample"] ++
    (if spec.capture == some .word then ["arg"] else []) ++ ["count", "residue"] ++ (if spec.inPlace then [] else ["left"])
  return { declaration with labels := code.2.reverse, body := code.1, locals := locals.map (fun n => slot n .word false) }

/-- Source signature whose canonical loop will be constructed by the checker. -/
def MapSpec.declaration (spec : MapSpec) (name origin location : String) (isPrivate : Bool) : Proc :=
  spec.procedure name origin location isPrivate false

def MapSpec.elaborate (spec : MapSpec) (name origin location : String) (isPrivate : Bool) : Proc :=
  spec.procedure name origin location isPrivate true

end Vive.Core
