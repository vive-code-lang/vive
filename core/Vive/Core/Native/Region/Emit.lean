-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Region.Plan
import Vive.Core.Native.Operands

/-! A shape-only walk admits the complete memory trace before a target-policy
    expression executes. Declining re-enters the original worker with all of
    its checked exits, including any observable stores before refusal. -/
namespace Vive.Core.Native.Region

private inductive Phase where | shape | data
  deriving BEq

private structure Render where
  proc : CheckedProc
  slots : Array Slot
  table : Leaves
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

private def Render.payloadWord (r : Render) : Arg → Bool
  | .reg i => r.plan.payload[i]! != 0
  | .lit _ => false

private def Render.shapeOutput (r : Render) (i : Nat) :=
  r.slots[i]!.ty == .word && r.plan.payload[i]! == 0

private def Render.fit (r : Render) (arg : Arg) (bits : Nat) : List String :=
  if bits == 64 || r.payloadWord arg then []
  else if let .lit n := arg then
    if n.toNat < 2^bits then [] else ["return false;"]
  else [s!"if ({word arg} > UINT{bits}_MAX) return false;"]

private def Render.numeric (r : Render) (leaf : Leaf) (args : List Nat) := Id.run do
  let actual := args.toArray
  let atIndex := fun (i : Nat) => value actual[i]!
  let expression := match leaf with
    | .expression p f => f.render p atIndex (fun n => s!"vv_ieee_{p.spelling}(UINT{p.width}_C({n}))")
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

private def inside (view : Nat) (index : Arg) (layout : ByteLayout) :=
  s!"if ({word index} > n{view} || n{view} - {word index} < {layout.bytes}) return false;"

private def Render.step (r : Render) (phase : Phase) (pc : Nat) : List String := Id.run do
  let shape := phase == .shape
  match r.proc.code[pc]! with
  | .ret ok => return [if ok then "goto finished;" else "return false;"]
  | .step op .. => match op with
    | .drop _ | .clear _ => return []
    | .set d a => return [s!"v{d} = {word a};"]
    | .bin b d a c =>
      let capture := match r.plan.scales[pc]! with
        | none => []
        | some s => if shape then [s!"if ({word s.index} > UINT64_MAX / {s.width}) return false;"]
                    else [s!"e{pc} = {word s.index};"]
      return capture ++ [s!"v{d} = {binary b a c};"]
    | .len d v => return [s!"v{d} = n{v};"]
    | .scalar d (.copy s) | .move s d =>
      if shape && r.slots[s]!.ty != .word then return []
      return [s!"v{d} = v{s};"]
    | .byteLoad d v i l =>
      if shape then return [inside v i l]
      return [s!"v{d} = {ordered l (r.address pc v i l false)};"]
    | .byteStore v i a l =>
      if shape then return inside v i l :: r.fit a (8*l.bytes)
      return [s!"{r.address pc v i l true} = {ordered l (word a)};"]
    | .scalar d (.fromBits p a) =>
      if shape then return r.fit a p.width
      return [s!"v{d} = vv_ieee_{p.spelling}({word a});"]
    | .scalar d (.bits p s) =>
      if shape then return []
      return [s!"v{d} = vv_ieee_bits{p.width}(v{s});"]
    | .call n _ args [] =>
      let leaf := r.table[n]!
      if !shape then return [r.numeric leaf args]
      if leaf matches .fromWord then return r.fit (.reg args.head!) 32
      return []
    | _ => unreachable!
  | _ => unreachable!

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
      if phase == .shape then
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
        formal := formal.push ((if s.ty == .bytes then "const " else "") ++ s!"uint8_t *p{i}")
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
  let mut lines := #[s!"static VV_IEEE_NATIVE_LEAF bool {designator}(" ++
                      String.intercalate ", " params.formal ++ ") {"]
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

def emit? (e : Emitter) (leaves : Leaves) : Option Emission := do
  guard (e.loopLowering && !e.banked && e.placeResults.isEmpty)
  let plan ← plan? e.proc leaves
  guard (!e.faulty.contains e.proc.decl.name)
  let r : Render := ⟨e.proc,e.slots,leaves,plan,e.toModule.symbol e.proc.decl.name ++ "_region"⟩
  let guardLine := "#if (defined(__clang__) || defined(__GNUC__)) && defined(VV_BIG_WORD) && defined(VV_LITTLE_WORD)"
  let mut definition := #[guardLine]
  let mut widths := #[]
  let mut casts := #[]
  for ins in e.proc.code do
    match ins with
    | .step (.byteLoad _ _ _ l) .. | .step (.byteStore _ _ _ l) .. =>
      unless widths.contains l.bytes do widths := widths.push l.bytes
    | .step (.call n ..) .. =>
      if let some (.convert p q) := leaves[n]? then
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
