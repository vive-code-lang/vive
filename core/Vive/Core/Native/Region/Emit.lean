-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Region.Memory
import Vive.Core.Native.Region.Disjoint
import Vive.Core.Native.Operands
import Vive.Core.Native.Scalar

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
  access : ViewAccess
  floating : Option FloatingMemory := none

private def word (a : Arg) := C.word (fun i => s!"v{i}") a
private def value (i : Nat) := s!"v{i}"
private def shapeName (r : Render) := r.stem ++ "_shape"
private def dataName (r : Render) :=
  r.stem ++ (r.floating.elim "_data" fun f => if f.fixed.isEmpty then "_aligned" else "_fixed")
private def aliasName (r : Render) (width : Nat) := s!"{r.stem}_u{8*width}"
private def floatingAlias (r : Render) (p : IEEE.Precision) := s!"{r.stem}_{p.spelling}"
private def fixedAlias (r : Render) (p : IEEE.Precision) (bytes : Nat) :=
  floatingAlias r p ++ "_array_" ++ toString (bytes / (p.width / 8))
private def Render.alignedAt? (r : Render) (pc : Nat) := r.floating.bind fun f => f.sites[pc]!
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

private def Render.numeric (r : Render) (leaf : Leaf) (args : List Nat)
    (loaded : Option (Nat × String)) (typedRead : Bool) := Id.run do
  let actual := args.toArray
  let atIndex := fun (i : Nat) => value actual[i]!
  let expression := match leaf with
    | .expression p f kinds _ =>
      let operand := loaded.filter fun (slot,_) => typedRead || (f.inputs.filter fun i => actual[i]! == slot).length > 1
      let input := fun i =>
        let v := match operand with
          | some (slot,read) => if actual[i]! == slot then read else atIndex i
          | none => atIndex i
        nativeWordOperand kinds[i]! v
      f.render p input (fpLiteral p)
    | .fromWord => "(double)(uint32_t)" ++ atIndex 0
    | .convert p q => castName r p q ++ "(" ++ atIndex 0 ++ ")"
  return value args.getLast! ++ " = " ++ expression ++ ";"

private def Render.address (r : Render) (pc view : Nat) (index : Arg) (layout : ByteLayout)
    (mutable : Bool) := Id.run do
  let qualifier := if mutable then "" else "const "
  let ty := (r.alignedAt? pc).elim (aliasName r layout.bytes) (floatingAlias r)
  let ptr := qualifier ++ ty ++ " *"
  let bridge := "(" ++ qualifier ++ "void *)"
  let base := "p" ++ toString view
  match r.plan.elements[pc]! with
  | some elt =>
    let offset := match elt with
      | .constant n => s!"UINT64_C({n})" | .scaled producer => s!"e{producer}"
    if let some p := r.alignedAt? pc then
      if let some bytes := r.floating.bind (fun f => f.fixed.lookup (view, p)) then
        let array := qualifier ++ fixedAlias r p bytes ++ " *"
        return "((" ++ array ++ ")" ++ bridge ++ base ++ ")->cell[" ++ offset ++ "]"
    return "((" ++ ptr ++ ")" ++ bridge ++ base ++ ")[" ++ offset ++ "]"
  | none => return "*(" ++ ptr ++ ")" ++ bridge ++ "(" ++ base ++ " + " ++ word index ++ ")"

/-- A load and its bitcast immediately before a formula are the same native
    read at all occurrences. Keeping it in the expression lets the driver see
    the source of a conditional operand, including in either result arm. -/
private def Render.immediateLoad? (r : Render) (pc : Nat) : Option (Nat × String) := do
  guard (pc ≥ 2)
  let .step (.byteLoad raw view index layout) next _ := r.proc.code[pc-2]! | none
  let .step (.scalar d (.fromBits p (.reg source))) last _ := r.proc.code[pc-1]! | none
  guard (next == pc-1 && last == pc && raw == source && index != .reg raw)
  let some (.result castSite _ _) := r.proc.graph.valueAt? pc d | none
  let some (.result loadSite _ _) := r.proc.graph.valueAt? (pc-1) source | none
  guard (castSite == pc-1 && loadSite == pc-2)
  if (r.alignedAt? (pc-2)).isSome then return (d, r.address (pc-2) view index layout false)
  return (d, "vv_ieee_" ++ p.spelling ++ "(" ++ ordered layout (r.address (pc-2) view index layout false) ++ ")")

private def inside (view : Nat) (index : Arg) (layout : ByteLayout) :=
  s!"if ({word index} > n{view} || n{view} - {word index} < {layout.bytes}) return false;"

private def Render.step (r : Render) (phase : Phase) (pc : Nat) (precededByRead := false) : List String := Id.run do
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
    | .divmod q rem a b =>
      if b == .lit 0 then return ["return false;"]
      let check := if shape && (b matches .reg _) then "if (!divisor) return false; " else ""
      -- Either result may replace an operand. Snapshot both before writing.
      return ["{ const uint64_t dividend = " ++ word a ++ ", divisor = " ++ word b ++ "; " ++
              check ++ s!"v{q} = dividend / divisor; v{rem} = dividend % divisor; " ++ "}"]
    | .len d v => return [s!"v{d} = n{v};"]
    | .scalar d (.copy s) | .move s d =>
      if shape && r.slots[s]!.ty != .word then return []
      return [s!"v{d} = v{s};"]
    | .byteLoad d v i l =>
      if shape then return [inside v i l]
      let source := r.address pc v i l false
      if (r.alignedAt? pc).isSome then return [s!"v{d} = {source};"]
      if let some p := r.plan.floatWords[d]! then
        return [s!"if ({ordered l "1"} == 1) (memcpy)(&v{d}, &({source}), sizeof(v{d}));",
                s!"else v{d} = vv_ieee_{p.spelling}({ordered l source});"]
      return [s!"v{d} = {ordered l source};"]
    | .byteStore v i a l =>
      if shape then return inside v i l :: r.fit a (8*l.bytes)
      let dest := r.address pc v i l true
      if let .reg s := a then
        if (r.alignedAt? pc).isSome then return [s!"{dest} = v{s};"]
        if let some p := r.plan.floatWords[s]! then
          let raw := s!"vv_ieee_bits{p.width}(v{s})"
          return [s!"if ({ordered l "1"} == 1) (memcpy)(&({dest}), &v{s}, sizeof(v{s}));",
                  s!"else {dest} = {ordered l raw};"]
      return [s!"{dest} = {ordered l (word a)};"]
    | .scalar d (.fromBits p a) =>
      if shape then return r.fit a p.width
      if let .reg s := a then
        if r.plan.floatWords[s]!.isSome then return [s!"v{d} = v{s};"]
      return [s!"v{d} = vv_ieee_{p.spelling}({word a});"]
    | .scalar d (.bits p s) =>
      if shape then return []
      if r.plan.floatWords[d]!.isSome then return [s!"v{d} = v{s};"]
      return [s!"v{d} = vv_ieee_bits{p.width}(v{s});"]
    | .call n _ args [] =>
      let leaf := r.table[n]!
      if !shape then
        let read := if precededByRead then r.immediateLoad? pc else none
        return [r.numeric leaf args read ((r.alignedAt? (pc-2)).isSome)]
      return (leaf.integerOperands args).filterMap fun (i,kind) => do
        guard (!r.payloadWord (.reg i))
        let invalid ← invalidNativeWord? kind (value i)
        return s!"if ({invalid}) return false;"
    | _ => unreachable!
  | _ => unreachable!

private partial def Render.sequence (r : Render) (phase : Phase) (body : Array Body)
    (lines : Array String) : Array String := Id.run do
  let mut out := lines
  for h : i in [:body.size] do
    match body[i] with
    | .step pc =>
      -- A read can be an operand only along one straight-line path. A join
      -- or backedge may have changed the view since the checked value was read.
      let consecutive := i ≥ 2 && match body[i-2]!, body[i-1]! with
        | .step a, .step b => a + 2 == pc && b + 1 == pc
        | _, _ => false
      out := out ++ (r.step phase pc consecutive).toArray
    | .branch pc yes no =>
      out := Render.sequence r phase yes (out.push ("if (" ++ test r pc ++ ") {"))
      if !no.isEmpty then out := Render.sequence r phase no (out.push "} else {")
      out := out.push "}"
    | .loop l inside =>
      let condition := if l.positive then test r l.test else "!(" ++ test r l.test ++ ")"
      let prelude := l.before.toList.flatMap (r.step phase)
      if phase == .data && r.plan.order.headers.contains l.head then
        out := out.push "#ifdef __clang__" |>.push "#pragma clang loop vectorize(disable) interleave(disable)" |>.push "#endif"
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
      else if l.before.any (fun pc => r.proc.code[pc]! matches .step (.divmod ..) ..) then
        out := (out.push "for (;;) {") ++ prelude.toArray
        out := out.push ("if (!(" ++ condition ++ ")) break;")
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
        let pointer := if r.access.written[i]! then "uint8_t *restrict " else "const uint8_t *"
        formal := formal.push (pointer ++ s!"p{i}")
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
  if phase == .data && r.plan.order.allLoops then
    lines := #["#if defined(__GNUC__) && !defined(__clang__)", "__attribute__((optimize(\"no-tree-loop-vectorize\")))", "#endif"]
  lines := lines.push (s!"static VV_IEEE_NATIVE_LEAF bool {designator}(" ++
                       String.intercalate ", " params.formal ++ ") {")
  for h : i in [:r.slots.size] do
    let s := r.slots[i]
    if s.ty.isByteView || (i < argc && s.live) then continue
    if phase == .shape && (s.ty != .word || r.plan.payload[i]! != 0) then continue
    let ty := match s.ty, r.plan.floatWords[i]! with
      | .fp p, _ | _, some p => precision p
      | _, _ => "uint64_t"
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

private def FloatingMemory.orderGuard (f : FloatingMemory) :=
  "#if __BYTE_ORDER__ == " ++ (if f.bigEndian then "__ORDER_BIG_ENDIAN__" else "__ORDER_LITTLE_ENDIAN__")

private def FloatingMemory.aligned (f : FloatingMemory) (e : Emitter) :=
  String.intercalate " && " (f.views.map fun (i,p) =>
    "((uintptr_t)" ++ e.place i ++ ".data % _Alignof(" ++ precision p ++ ") == 0)")

/-- A call window can contain a UInt64 count too large for a C aggregate.
    Its byte range must fit pointer differences and its layout's signed bit offsets. -/
private def FloatingMemory.targetSizeGuard (f : FloatingMemory) :=
  let bytes := f.fixed.foldl (fun n a => max n a.2) 0
  s!"#if PTRDIFF_MAX >= UINT64_C({bytes}) && INT64_MAX / CHAR_BIT >= UINT64_C({bytes-1})"

private def FloatingMemory.lengthGuard (f : FloatingMemory) (e : Emitter) :=
  String.intercalate " && " ((f.fixed.map fun ((i,_),bytes) => (i,bytes)).eraseDups.map fun (i,bytes) =>
    e.place i ++ s!".len == UINT64_C({bytes})")

def emit? (e : Emitter) (configuration : Configuration) : Option Emission := do
  let leaves := configuration.leaves
  guard (e.loopLowering && !e.banked && e.placeResults.isEmpty)
  let plan ← plan? e.proc leaves
  guard (!e.faulty.contains e.proc.decl.name)
  let r : Render := ⟨e.proc,e.slots,leaves,plan,e.toModule.symbol e.proc.decl.name ++ "_region",ViewAccess.ofProc e.proc,none⟩
  let memories := FloatingMemory.plans e.proc plan
  -- GCC's function-level policy applies when every data loop is ordered.
  -- A mixed region has a per-loop lowering on Clang and a checked fallback elsewhere.
  let drivers := if plan.order.headers.isEmpty || plan.order.allLoops then
                   "(defined(__clang__) || defined(__GNUC__))" else "defined(__clang__)"
  let guardLine := "#if " ++ drivers ++ " && defined(VV_BIG_WORD) && defined(VV_LITTLE_WORD)"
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
  for f in memories do
    definition := definition.push f.orderGuard
    for p in [IEEE.Precision.binary32, .binary64] do
      if f.views.any (·.2 == p) then
        definition := definition.push ("typedef " ++ precision p ++ " " ++ floatingAlias r p ++
                                        " __attribute__((may_alias));")
    let aligned := {r with floating := some f}
    definition := definition.push (aligned.function .data (aligned.parameters e .data))
    if let some fixed := f.fixedLayout? e.proc.decl.name configuration.fixedViews then
      definition := definition.push fixed.targetSizeGuard
      for (p,bytes) in (fixed.fixed.map fun ((_,p),bytes) => (p,bytes)).eraseDups do
        let name := fixedAlias r p bytes
        definition := definition.push ("typedef struct __attribute__((may_alias)) { " ++
          floatingAlias r p ++ s!" cell[{bytes / (p.width / 8)}]; " ++ "} " ++ name ++ ";")
      let array := {r with floating := some fixed}
      definition := definition.push (array.function .data (array.parameters e .data)) |>.push "#endif"
    definition := definition.push "#endif"
  definition := definition.push "VV_IEEE_NATIVE_END" |>.push "#endif"
  let dispatch := fun (frame : Emitter) => Id.run do
    let outputs := r.proc.decl.args.zipIdx.filterMap fun (s,i) => if s.live then none else some i
    let args := fun phase => String.intercalate ", " (r.parameters frame phase).actual
    let separated := (r.access.condition frame.place).map (· ++ " && ") |>.getD ""
    let call := fun renderer => "if (!" ++ dataName renderer ++ "(" ++ args .data ++ ")) return false;"
    let specialized := memories.flatMap fun f =>
      let arrays := (f.fixedLayout? e.proc.decl.name configuration.fixedViews).toList.flatMap fun fixed =>
        [fixed.targetSizeGuard, "if (" ++ fixed.lengthGuard frame ++ " && " ++ f.aligned frame ++
          ") { " ++ call {r with floating := some fixed} ++ " } else", "#endif"]
      [f.orderGuard] ++ arrays ++
        ["if (" ++ f.aligned frame ++ ") { " ++ call {r with floating := some f} ++ " } else", "#endif"]
    return [guardLine,"{"] ++ outputs.map (fun i => frame.layout.ctype r.slots[i]!.ty ++ s!" result{i};") ++
      ["if (" ++ separated ++ shapeName r ++ "(" ++ args .shape ++ ")) {"] ++ specialized ++ [call r] ++
      outputs.map (fun i => frame.place i ++ s!" = result{i};") ++ ["return true;","}","}","#endif"]
  return ⟨String.intercalate "\n" definition.toList,dispatch⟩

end Vive.Core.Native.Region
