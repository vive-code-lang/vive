import Vive.Values.IdentityMap.Plan
import Vive.Values.LowWordPlan
import Vive.Values.StoredWordPlan
import Vive.Values.Native.Instructions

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

/-- A straight-line modular calculation has no wide comparisons or per-element
    effects. Its final word must fit the store for every incoming value. -/
private def fitsLane (mapper : CheckedProc) (output : ByteLayout) : Bool := Id.run do
  let mut bounds := StoredWord.entry mapper
  for pc in [:mapper.code.size] do
    match mapper.code[pc]! with
    | .ret ok => return ok && StoredWord.argBound bounds (.reg 0) ≤ output.maxValue.toNat
    | .step op next _ =>
      if next != pc + 1 then return false
      match op with
      | .set .. => pure ()
      | .bin fn .. => if !LowWord.modular fn then return false
      | _ => return false
      bounds := StoredWord.transfer bounds op true
    | _ => return false
  return false

open Instructions

/-- Keep the scalar CFG for unmatched shapes and ranges. Inside the counted
    loop the same checked mapper runs once between each read and write. -/
def render? (p : Checked) (e : Emitter) (plans : List (List Nat))
    (window : Option (Window.Plan e.proc)) (ranges : Range.Plan e.proc) (hot : Bool) :
    Option (Nat × Statement) := do
  let spec ← e.proc.decl.byteMap
  guard (!spec.reverseInput && spec.capture == some .word)
  let mapper ← p.findProc? spec.mapper
  guard (fitsLane mapper spec.output)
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
  let tests := [s!"{read} == 0", s!"{written} == 0", s!"{length} == {src}.len",
    s!"{length} % {iw} == 0", s!"{length} / {iw} <= {dst}.len / {ow}"]
  let sample := e.place call.sample
  let store := label head ++ "_map_store"
  let header := ["if (" ++ String.intercalate " && " tests ++ ") {",
    s!"  const size_t elements = (size_t){length} / {iw};",
    "  for (size_t i = 0; i < elements; ++i) {", "    {"] ++
    readElement spec.input (s!"{src}.data + i * {iw}") ++
    [s!"    {sample} = value;", "    }", s!"    {e.place call.argument} = {e.place (b.dest+1)};"]
  let checked : Statement := match oversizedElement spec.output with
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
