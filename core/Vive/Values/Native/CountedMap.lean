import Vive.Values.IdentityMap.Plan
import Vive.Values.LowWordPlan
import Vive.Values.StoredWordPlan
import Vive.Values.Native.Instructions

open Vive.C (Statement)

namespace Vive.Values.Native.CountedMap

/-- The preflight applies separately to input and output. Both the address
    multiplication and the full unaligned element fit the actual byte view. -/
theorem elementFits {i count width capacity : Nat} (inside : i < count)
    (fits : count ≤ capacity / width) : i * width + width ≤ capacity := by
  calc
    i * width + width = (i + 1) * width := (Nat.succ_mul i width).symm
    _ ≤ count * width := Nat.mul_le_mul_right _ inside
    _ ≤ capacity / width * width := Nat.mul_le_mul_right _ fits
    _ ≤ capacity := Nat.div_mul_le_self _ _

private structure Call where
  pc : Nat
  op : Op
  sample : Nat
  argument : Nat
  success : Nat
  refusal : Nat
  oversized : Nat

/-- The matched scalar body has one call. Only terminal refusals can leave
    the counted loop without restoring all its private scalar temporaries. -/
private def callAt? (proc : CheckedProc) (pc : Nat) : Option Call := do
  let .step (op@(.call _ [] [sample,argument] [])) success refusal ← proc.code[pc]? | none
  let .step (.cmp .le (.reg checked) (.lit _)) _ oversized ← proc.code[success]? | none
  guard (sample == checked)
  let .ret false ← proc.code[refusal]? | none
  let .ret false ← proc.code[oversized]? | none
  return ⟨pc,op,sample,argument,success,refusal,oversized⟩

/-- A successful return from this mapper executes these operations in order. -/
private def modularOps? (mapper : CheckedProc) : Option (List Op) := Id.run do
  if mapper.decl.foreignSymbol.isSome then return none
  let mut ops := []
  for pc in [:mapper.code.size] do
    match mapper.code[pc]! with
    | .ret ok => return if ok then some ops.reverse else none
    | .step op next _ =>
      if next != pc + 1 then return none
      match op with
      | .set .. => pure ()
      | .bin fn .. => if !LowWord.modular fn then return none
      | _ => return none
      ops := op :: ops
    | _ => return none
  return none

/-- Compare only width-bounded values in an ordered mapper. A scalar tail call
    forwards bounds into its helper without changing the real call or its ABI. -/
private def orderedLane (program : Checked) (width : Nat) :
    Nat → CheckedProc → StoredWord.Bounds → Option String
  | 0, _, _ => none
  | fuel + 1, mapper, initial => Id.run do
    if mapper.decl.foreignSymbol.isSome then return none
    let mut bounds := initial
    let mut movesOnly := true
    let mut ordered := false
    let fits := fun facts arg => StoredWord.argBound facts arg ≤ width
    for pc in [:mapper.code.size] do
      match mapper.code[pc]! with
      | .ret ok => return if ok && ordered && fits bounds (.reg 0) then some mapper.decl.name else none
      | .step op next _ =>
        if next != pc + 1 then return none
        match op with
        | .set .. => pure ()
        | .bin .shr _ _ (.lit _) => movesOnly := false
        | .bin fn .. =>
          if !LowWord.modular fn then return none
          movesOnly := false
        | .select cmp _ x y t v =>
          let narrow := if StoredWord.selectsMin cmp x y t v then fits bounds x || fits bounds y
            else StoredWord.selectsMin cmp x y v t && fits bounds x && fits bounds y
          unless narrow do return none
          movesOnly := false
          ordered := true
        | .call name [] args [] =>
          if !movesOnly || args.head? != some 0 then return none
          let some (.ret true) := mapper.code[next]? | return none
          let some callee := program.findProc? name | return none
          if callee.decl.args.length != args.length ||
              !callee.decl.args.all (fun slot => slot.ty == .word && slot.live &&
                callee.decl.yes.contains slot.name) then return none
          let mut entry := StoredWord.entry callee
          for (slot, i) in args.zipIdx do
            entry := entry.setIfInBounds i (bounds[slot]?.getD 0)
          return orderedLane program width fuel callee entry
        | _ => return none
        bounds := StoredWord.transfer bounds op true
      | _ => return none
    return none

structure Selection where
  name : String
  orderedHelper : Option String := none
  guardCapture : Bool := false

/-- A map that fits only under a bound on its capture tests that bound once.
    Larger captures take the original checked loop, including its first refusal. -/
def plan (program : Checked) : List Selection := program.procs.filterMap fun row => do
  let spec ← row.decl.byteMap
  guard (!spec.reverseInput && spec.capture == some .word)
  let mapper ← program.findProc? spec.mapper
  let initial := (StoredWord.entry mapper).setIfInBounds 0 (StoredWord.encode spec.input.maxValue.toNat)
  let limit := spec.output.maxValue.toNat
  if let some ops := modularOps? mapper then
    if StoredWord.resultBound initial ops ≤ limit then return { name := row.decl.name }
    let guarded := initial.setIfInBounds 1 (StoredWord.encode limit)
    guard (StoredWord.resultBound guarded ops ≤ limit)
    return { name := row.decl.name, guardCapture := true }
  let helper ← orderedLane program (min spec.output.maxValue.toNat 65535) program.procs.length mapper initial
  return { name := row.decl.name, orderedHelper := some helper }

open Instructions

/-- Keep the scalar CFG for unmatched shapes and ranges. Inside the counted
    loop the same checked mapper runs once between each read and write. -/
def render? (p : Checked) (e : Emitter) (plans : List (List Nat))
    (window : Option (Window.Plan e.proc)) (ranges : Range.Plan e.proc) (hot : Bool) :
    Option (Nat × Statement) := do
  let spec ← e.proc.decl.byteMap
  guard e.countedWordMap
  let args : List Ty := if spec.inPlace then [.mutbytes,.word,.word] else [.bytes,.mutbytes,.word,.word]
  guard (e.proc.decl.args.map (·.ty) == args)
  let (head,b) ← (List.range e.proc.code.size).findSome? fun pc =>
    (IdentityMap.matchBody e.proc spec pc).map fun b => (pc,b)
  let .step _ start _ ← e.proc.code[head]? | none
  let offset ← (List.range (e.proc.code.size - start)).find? fun i =>
    match e.proc.code[start+i]? with
    | some (.step (.call ..) ..) => true
    | _ => false
  let call ← callAt? e.proc (start+offset)
  let invoke ← (emitOp p e plans call.pc call.op call.success call.refusal window ranges hot).toOption
  let src := e.place b.source
  let dst := e.place b.dest
  let read := e.place b.read
  let written := e.place b.written
  let length := e.place b.length
  let iw := spec.input.bytes
  let ow := spec.output.bytes
  let capture := e.place (b.dest+1)
  let limit := s!"UINT64_C({spec.output.maxValue.toNat})"
  let tests := [s!"{read} == 0", s!"{written} == 0", s!"{length} == {src}.len",
    s!"{length} % {iw} == 0", s!"{length} / {iw} <= {dst}.len / {ow}"] ++
    (if e.guardWordMapCapture then [s!"{capture} <= {limit}"] else [])
  let sample := e.place call.sample
  let store := label head ++ "_map_store"
  let header := ["if (" ++ String.intercalate " && " tests ++ ") {",
    s!"  const size_t elements = (size_t){length} / {iw};",
    "  for (size_t i = 0; i < elements; ++i) {", "    {"] ++
    readElement spec.input (s!"{src}.data + i * {iw}") ++
    [s!"    {sample} = value;", "    }", s!"    {e.place call.argument} = {capture};"]
  -- The capture guard establishes the second input bound used by resultBound.
  -- The mapper still runs before every store, and its refusal still leaves the loop.
  let checked : Statement := if e.guardWordMapCapture then "" else match oversizedElement spec.output with
    | none => ""
    | some test => "if (" ++ test ++ ") " ++ go call.oversized ++ "\n"
  let tail := writeElement spec.output (s!"{dst}.data + i * {ow}") ++
    ["    }", "  }", s!"  {read} = {length};", s!"  {written} = elements * {ow};"]
  let fast := Statement.text (String.intercalate "\n" header ++ "\n") ++
    invoke.retarget (label call.success) store ++ "\n" ++ Statement.mark store ++
    (" {\n    const uint64_t value = " ++ sample ++ ";\n") ++ checked ++
    (String.intercalate "\n" tail ++ "\n  ") ++ go b.finish ++ "\n}\n"
  return (head,fast)

end Vive.Values.Native.CountedMap
