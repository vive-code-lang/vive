-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ArithmeticRegion.Plan
import Vive.Core.Native.Scalar
import Vive.Core.Native.Operands

/-! A shape-only walk admits the complete memory trace before a target-policy
    expression executes. Declining re-enters the original worker with all of
    its checked exits, including any observable stores before refusal. -/
namespace Vive.Core.Native.Region

open Optimizer.ArithmeticRegion

private inductive Phase where | shape | data
  deriving BEq

private structure Render where
  proc : CheckedProc
  slots : Array Slot
  plan : Plan
  stem : String

private def word (a : Arg) := C.word (fun i => s!"v{i}") a
private def value (i : Nat) := s!"v{i}"
private def shapeName (r : Render) := r.stem ++ "_shape"
private def dataName (r : Render) := r.stem ++ "_data"
private def aliasName (r : Render) (width : Nat) := s!"{r.stem}_u{8*width}"
private def castName (r : Render) (p q : IEEE.Precision) := s!"{r.stem}_{p.spelling}_{q.spelling}"
private def precision : IEEE.Precision → String
  | .binary32 => "float"
  | .binary64 => "double"

private def ordered (l : ByteLayout) (word : String) :=
  if l.bytes == 1 then word else
  let op := if l.bigEndian then "VV_BIG_WORD" else "VV_LITTLE_WORD"
  op ++ "(" ++ toString (8*l.bytes) ++ ", " ++ word ++ ")"

private def cmpText (c : Cmp) (a b : Arg) :=
  word a ++ (match c with | .eq => " == " | .lt => " < " | .le => " <= ") ++ word b

private def test (r : Render) (pc : Nat) : String :=
  match (r.proc.code[pc]! : Instr) with
  | .step (.cmp c a b) .. => cmpText c a b
  | _ => unreachable!

private def binary (fn : Bin) (a b : Arg) := Id.run do
  let right := if fn matches .shl | .shr then "(" ++ word b ++ " & 63)" else word b
  let op := match fn with
    | .add => "+" | .sub => "-" | .mul => "*" | .band => "&" | .bor => "|"
    | .xor => "^" | .shl => "<<" | .shr => ">>" | _ => unreachable!
  return word a ++ " " ++ op ++ " " ++ right

private def Render.shapeOutput (r : Render) (i : Nat) :=
  r.slots[i]!.ty == .word && r.plan.payload[i]! == 0

private def Render.numeric (r : Render) (leaf : Leaf) (args : List Nat) := Id.run do
  let actual := args.toArray
  let atIndex := fun (i : Nat) => value actual[i]!
  let expression := match leaf with
    | .expression p f kinds _ =>
      let input := fun i => nativeWordOperand kinds[i]! (atIndex i)
      f.render p input (fpLiteral p)
    | .fromWord => "(double)(uint32_t)" ++ atIndex 0
    | .convert p q => castName r p q ++ "(" ++ atIndex 0 ++ ")"
  return value args.getLast! ++ " = " ++ expression ++ ";"

private def Render.address (r : Render) (pc view : Nat) (index : Arg) (layout : ByteLayout)
    (mutable : Bool) := Id.run do
  let qualifier := if mutable then "" else "const "
  let ptr := qualifier ++ aliasName r layout.bytes ++ " *"
  let bridge := "(" ++ qualifier ++ "void *)"
  let base := "p" ++ toString view
  match r.plan.elements[pc]! with
  | some elt =>
    let offset := match elt with
      | .constant n => s!"UINT64_C({n})" | .scaled producer => s!"e{producer}"
    return "((" ++ ptr ++ ")" ++ bridge ++ base ++ ")[" ++ offset ++ "]"
  | none => return "*(" ++ ptr ++ ")" ++ bridge ++ "(" ++ base ++ " + " ++ word index ++ ")"

private def checkedWord (arg : Arg) (signed32 : Bool) :=
  if signed32 then signed32Offset (word arg) else word arg

private def checkBound (c : Optimizer.ArithmeticRegion.Check) :=
  let v := checkedWord c.arg c.signed32
  match c.bound with
  | .maximum n => s!"if ({v} > UINT64_C({n})) return false;"
  | .extent view bytes => s!"if ({v} > n{view} || n{view} - {v} < {bytes}) return false;"

private def Render.dataStep (r : Render) (pc : Nat) : Op → String
  | .byteLoad d v i l => s!"v{d} = {ordered l (r.address pc v i l false)};"
  | .byteStore v i a l => s!"{r.address pc v i l true} = {ordered l (word a)};"
  | .scalar d (.fromBits p a) => s!"v{d} = vv_ieee_{p.spelling}({word a});"
  | .scalar d (.bits p s) => s!"v{d} = vv_ieee_bits{p.width}(v{s});"
  | .call _ _ args [] => r.numeric r.plan.calls[pc]!.get! args
  | _ => unreachable!

private def Render.step (r : Render) (phase : Phase) (pc : Nat) : List String :=
  let shape := phase == .shape
  let checks := if shape then r.plan.checks[pc]!.map checkBound else []
  checks ++ match r.proc.code[pc]! with
  | .ret ok => [if ok then "goto finished;" else "return false;"]
  | .step op .. => match op with
    | .drop _ | .clear _ => []
    | .set d a => [s!"v{d} = {word a};"]
    | .bin b d a c =>
      let capture := match r.plan.scales[pc]! with
        | none => []
        | some s => if shape then [] else [s!"e{pc} = {word s.index};"]
      capture ++ [s!"v{d} = {binary b a c};"]
    | .len d v => [s!"v{d} = n{v};"]
    | .scalar d (.copy s) | .move s d =>
      if shape && r.slots[s]!.ty != .word then [] else [s!"v{d} = v{s};"]
    | _ => if shape then [] else [r.dataStep pc op]
  | _ => unreachable!

/-- The last iteration supplies the ordinary upper-bound checks and final
    geometry. Walking back to the first must stay above zero in each checked
    operand's interval. Bias sign-extended i32 values into [0, UINT32_MAX]. -/
private def Render.window (r : Render) (rank : Nat) (w : Window) (body : Array Body) := Id.run do
  let limit := word w.limit
  let mut out := #["if (v" ++ toString rank ++ " < " ++ limit ++ ") {"]
  unless w.checks.isEmpty do
    out := out.push s!"const uint64_t preceding = {limit} - v{rank} - 1;"
  out := out.push s!"v{rank} = {limit} - 1;"
  for item in body do
    let .step pc := item | unreachable!
    for check in w.checks[pc]?.getD [] do
      let last := checkedWord check.arg check.signed32
      out := out.push s!"if (preceding > {last} / UINT64_C({check.stride})) return false;"
    out := out ++ (r.step .shape pc).toArray
  return out.push "}"

private partial def Render.sequence (r : Render) (phase : Phase) (body : Array Body)
    (lines : Array String) : Array String := Id.run do
  let mut out := lines
  for item in body do
    match item with
    | .step pc => out := out ++ (r.step phase pc).toArray
    | .branch pc yes no =>
      out := Render.sequence r phase yes (out.push ("if (" ++ test r pc ++ ") {"))
      if !no.isEmpty then out := Render.sequence r phase no (out.push "} else {")
      out := out.push "}"
    | .loop l inside =>
      let condition := if l.positive then test r l.test else "!(" ++ test r l.test ++ ")"
      let prelude := l.before.toList.flatMap (r.step phase)
      if phase == .data && r.plan.order.headers.contains l.head then
        out := out ++ #["#if defined(__clang__)", "#pragma clang loop vectorize(disable) interleave(disable)",
                        "#elif __GNUC__ >= 14", "#pragma GCC novector", "#endif"]
      if phase == .shape then
        if let some w := l.window then
          out := out ++ r.window l.rankSlot w inside
          continue
        -- Each dynamic entry must advance a finite, loop-carried word in one
        -- direction. On a stall or reversal the original path runs from entry.
        out := out.push "{" |>.push "uint64_t last = 0; int direction = 0; bool first = true;"
        out := (out.push "for (;;) {") ++ prelude.toArray
        out := out.push ("if (!(" ++ condition ++ ")) break;")
        out := out.push s!"uint64_t current = v{l.rankSlot};"
        out := out.push "if (!first) { int d = (current > last) - (current < last);"
        out := out.push "  if (!d || (direction && direction != d)) return false;"
        out := out.push "  direction = d; }"
        out := out.push "last = current; first = false;"
      else
        let setup := prelude.map fun line => line.dropRight 1
        out := out.push ("while (" ++ String.intercalate ", " (setup ++ [condition]) ++ ") {")
      out := (Render.sequence r phase inside out).push "}"
      if phase == .shape then out := out.push "}"
  return out

private structure Parameters where
  formal : List String
  actual : List String

private def Render.parameters (r : Render) (e : Emitter) (phase : Phase) : Parameters := Id.run do
  let shape := phase == .shape
  let mut formal := #[]
  let mut actual := #[]
  for (s,i) in r.proc.decl.args.zipIdx do
    let a := e.place i
    if s.ty.isByteView then
      if !shape then
        formal := formal.push ((if s.ty.byteCarrier == .bytes then "const " else "") ++ s!"uint8_t *p{i}")
        actual := actual.push (a ++ ".data")
      if shape || r.plan.lengths[i]! then
        formal := formal.push s!"size_t n{i}"
        actual := actual.push (a ++ ".len")
    else if s.live then
      if let .fp p := s.ty then
        unless shape do
          formal := formal.push (precision p ++ " " ++ value i)
          actual := actual.push s!"vv_ieee_{p.spelling}({a})"
      else
        formal := formal.push s!"uint64_t v{i}"
        actual := actual.push a
    else if r.shapeOutput i == shape then
      formal := formal.push (e.layout.ctype s.ty ++ s!" *out{i}")
      actual := actual.push s!"&result{i}"
  return ⟨formal.toList,actual.toList⟩

private def Render.function (r : Render) (phase : Phase) (params : Parameters) := Id.run do
  let designator := if phase == .shape then shapeName r else dataName r
  let argc := r.proc.decl.args.length
  let mut lines := #[]
  -- GCC before 14 supports the vectorization policy at function granularity.
  if phase == .data && !r.plan.order.headers.isEmpty then
    lines := #["#if !defined(__clang__) && __GNUC__ < 14",
               "__attribute__((optimize(\"no-tree-loop-vectorize\")))", "#endif"]
  lines := lines.push (s!"static VV_IEEE_NATIVE_LEAF bool {designator}(" ++
                       String.intercalate ", " params.formal ++ ") {")
  for h : i in [:r.slots.size] do
    let s := r.slots[i]
    if s.ty.isByteView || (i < argc && s.live) then continue
    if phase == .shape && (s.ty != .word || r.plan.payload[i]! != 0) then continue
    let ty := match s.ty with | .fp p => precision p | _ => "uint64_t"
    lines := lines.push (ty ++ " " ++ value i ++ ";")
  if phase == .data then
    for h : pc in [:r.plan.scales.size] do
      if r.plan.scales[pc].isSome then lines := lines.push s!"uint64_t e{pc};"
  lines := (r.sequence phase r.plan.body lines).push "finished:"
  for (s,i) in r.proc.decl.args.zipIdx do
    if !s.live && (r.shapeOutput i == (phase == .shape)) then
      let result := match s.ty with
        | .fp p => s!"vv_ieee_bits{p.width}(v{i})"
        | _ => value i
      lines := lines.push s!"*out{i} = {result};"
  return String.intercalate "\n" ((lines.push "return true;" |>.push "}").toList)

structure Emission where
  definitions : String
  dispatch : Emitter → List String

def emit (e : Emitter) (plan : Plan) : Emission := Id.run do
  let r : Render := ⟨e.proc,e.slots,plan,e.toModule.symbol e.proc.decl.name ++ "_region"⟩
  let guardLine := "#if (defined(__clang__) || defined(__GNUC__)) && defined(VV_BIG_WORD) && defined(VV_LITTLE_WORD)"
  let mut definition := #[guardLine]
  let mut widths := #[]
  let mut casts := #[]
  for h : pc in [:e.proc.code.size] do
    match e.proc.code[pc] with
    | .step (.byteLoad _ _ _ l) .. | .step (.byteStore _ _ _ l) .. =>
      unless widths.contains l.bytes do widths := widths.push l.bytes
    | .step (.call ..) .. =>
      if let some (.convert p q) := plan.calls[pc]! then
        unless casts.contains (p,q) do casts := casts.push (p,q)
    | _ => pure ()
  for width in widths do
    definition := definition.push (s!"typedef uint{8*width}_t {aliasName r width} " ++
                                    "__attribute__((aligned(1), may_alias));")
  for (p,q) in casts do
    definition := definition.push (s!"static VV_IEEE_NATIVE_LEAF {precision q} {castName r p q}" ++
      "(" ++ precision p ++ " x) { return (" ++ precision q ++ ")x; }")
  definition := definition.push (r.function .shape (r.parameters e .shape))
  definition := definition.push "VV_IEEE_NATIVE_BEGIN"
  definition := definition.push (r.function .data (r.parameters e .data))
  definition := definition.push "VV_IEEE_NATIVE_END" |>.push "#endif"
  let dispatch := fun (frame : Emitter) => Id.run do
    let outputs := r.proc.decl.args.zipIdx.filterMap fun (s,i) => if s.live then none else some i
    let args := fun phase => String.intercalate ", " (r.parameters frame phase).actual
    return [guardLine,"{"] ++ outputs.map (fun i => frame.layout.ctype r.slots[i]!.ty ++ s!" result{i};") ++
      ["if (" ++ shapeName r ++ "(" ++ args .shape ++ ")) {",
       "if (!" ++ dataName r ++ "(" ++ args .data ++ ")) return false;"] ++
      outputs.map (fun i => frame.place i ++ s!" = result{i};") ++ ["return true;","}","}","#endif"]
  return ⟨String.intercalate "\n" definition.toList,dispatch⟩

end Vive.Core.Native.Region
