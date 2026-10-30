import Vive.Values.Optimize.TerminalWords
import Vive.Values.Optimize.RecordReplay

/-! Validate fixed record reads and find which final rows must execute to
    reproduce the source's word state. The source needs no record declaration. -/
namespace Vive.Values.RecordValidation

inductive RowOp where
  | copy (dst : Nat) (value : Arg)
  | binary (fn : Bin) (dst : Nat) (left right : Arg)
  | read (dst index offset : Nat) (layout : ByteLayout) (failure : Nat)

def RowOp.destination : RowOp → Nat
  | .copy dst _ | .binary _ dst .. | .read dst .. => dst

def RowOp.fixedInputs : RowOp → List Nat
  | .copy _ a => RecordReplay.registers [a]
  | .binary _ _ a b => RecordReplay.registers [a,b]
  | .read .. => []

private def RowOp.inputs (op : RowOp) : List Nat :=
  match op with
  | .read _ i .. => [i]
  | _ => op.fixedInputs

def RowOp.field? : RowOp → Option (Nat × Nat)
  | .read _ _ offset layout failure => some (offset + layout.bytes,failure)
  | _ => none

abbrev Offsets := Std.HashMap Nat Nat

def RowOp.resultOffset (facts : Offsets) : RowOp → Option Nat
  | .copy _ (.reg i) => facts[i]?
  | .binary .add _ (.reg i) (.lit n) | .binary .add _ (.lit n) (.reg i) =>
    (facts[i]?).map (· + n.toNat)
  | _ => none

def RowOp.updateOffsets (op : RowOp) (facts : Offsets) : Offsets :=
  match op.resultOffset facts with
  | some n => facts.insert op.destination n
  | none => facts.erase op.destination

def RowOp.readKnown (facts : Offsets) : RowOp → Prop
  | .read _ index offset .. => facts[index]? = some offset
  | _ => True

def initialOffsets (cursor : Nat) : Offsets := ({} : Offsets).insert cursor 0

inductive AddressTrace (cursor : Nat) : List RowOp → Offsets → Prop where
  | start : AddressTrace cursor [] (initialOffsets cursor)
  | step (prior : AddressTrace cursor ops facts) (known : op.readKnown facts) :
    AddressTrace cursor (op :: ops) (op.updateOffsets facts)

private structure Step where
  pc : Nat
  op : RowOp

private def Step.write (s : Step) : RecordReplay.Write :=
  ⟨s.pc,s.op.destination,s.op.inputs⟩

private structure Body (cursor : Nat) where
  offsets : Offsets
  steps : List Step
  trace : AddressTrace cursor (steps.map Step.op) offsets

def extent (ends : List Nat) : Nat := ends.foldr max 0

/-- The largest recorded field end fits exactly when every field end fits. -/
theorem extent_le {ends : List Nat} {room : Nat} :
    extent ends ≤ room ↔ ∀ n ∈ ends, n ≤ room := by
  induction ends with
  | nil => simp [extent]
  | cons e rest ih =>
    change max e (extent rest) ≤ room ↔ _
    simp [Nat.max_le,ih]

/-- Every field emitted in a fitted copy lies inside the checked extent. -/
structure FittedRow (cursor last : Nat) where
  ops : List RowOp
  traced : ∃ facts, AddressTrace cursor ops.reverse facts
  within : ∀ op ∈ ops, ∀ n failure, op.field? = some (n,failure) → n ≤ last

/-- Only words used by a continuation need to be restored after a fitted row. -/
def FittedRow.forWords (row : FittedRow cursor last) (live : List Nat) : List RowOp :=
  (RecordReplay.selectWrites RowOp.destination RowOp.fixedInputs live row.ops.reverse).reverse

/-- The scalar continuation of a partial record can observe the full state. -/
def FittedRow.liveOps (row : FittedRow cursor last) : List RowOp :=
  row.forWords (row.ops.map RowOp.destination)

private def fitted (ops : List RowOp) (trace : AddressTrace cursor ops.reverse facts) :
    FittedRow cursor (extent ((ops.filterMap RowOp.field?).map Prod.fst)) :=
  ⟨ops, ⟨facts,trace⟩, fun op present n failure field => by
    apply (extent_le.mp (Nat.le_refl _)) n
    exact List.mem_map.mpr ⟨(n,failure),List.mem_filterMap.mpr ⟨op,present,field⟩,rfl⟩⟩

private def Body.assign (body : Body cursor) (pc : Nat) (op : RowOp) (known : op.readKnown body.offsets) : Body cursor :=
  ⟨op.updateOffsets body.offsets, ⟨pc,op⟩ :: body.steps, .step body.trace known⟩

/-- Copies and constant additions can form field addresses in scratch words.
    Other pure calculations kill the corresponding address fact. -/
private def lap (p : CheckedProc) (head view pc : Nat) (body : Body cursor) : Nat → Option (Body cursor × Nat)
  | 0 => none
  | fuel+1 => do
    match ← p.code[pc]? with
    | .jump next => if next == head then return (body,pc) else lap p head view next body fuel
    | .step (.set dst a) next _ =>
      lap p head view next (body.assign pc (.copy dst a) trivial) fuel
    | .step (.bin fn dst a b) next _ =>
      lap p head view next (body.assign pc (.binary fn dst a b) trivial) fuel
    | .step (.byteLoad word source (.reg pos) field) next failure =>
      guard (source == view)
      match known : body.offsets[pos]? with
      | none => none
      | some offset => lap p head view next (body.assign pc (.read word pos offset field failure) known) fuel
    | _ => none

/-- A completion can use unchanged words, words produced by the last row,
    or arbitrary scalar control flow. -/
inductive Completion where
  | stable (exit : TerminalWords.Exit)
  | afterRow (exit : TerminalWords.Exit)
  | scalar

def Completion.stable? : Completion → Option TerminalWords.Exit
  | .stable exit => some exit
  | _ => none

inductive Action (cursor last : Nat) where
  | validate (complete : TerminalWords.Exit) (short : Option TerminalWords.Exit)
  | replay (complete : Completion) (short : Option TerminalWords.Exit) (row : FittedRow cursor last)

def Action.total : Action cursor last → Bool
  | .validate _ (some _) => true
  | _ => false

structure Plan where
  back : Nat
  cursor : Nat
  view : Nat
  limit : Arg
  stride : Nat
  extent : Nat
  action : Action cursor extent
  bounded : 0 < stride ∧ stride < 2^63 ∧ extent < 2^63

/-- Summarize stable terminal edges. Otherwise a replayable lap can begin
    at the last fitted or visited row and leave the remaining edges intact. -/
def find? (p : CheckedProc) (observed : Bool → List Nat) (pc : Nat) : Option Plan := do
  let .step (.cmp .lt (.reg cursor) limit) read finish ← p.code[pc]? | none
  let .step (.byteLoad word view (.reg pos) field) next failure ← p.code[read]? | none
  guard (pos == cursor && word != cursor && (p.decl.slots[view]?).any (·.ty == .bytes))
  let initial : Body cursor := ⟨initialOffsets cursor,[],.start⟩
  let first := initial.assign read (.read word cursor 0 field failure) (by
    simp [RowOp.readKnown,initial,initialOffsets,Std.HashMap.getElem?_insert_self])
  let (body,back) ← lap p pc view next first p.code.size
  let stride ← body.offsets[cursor]?
  let row := body.steps.reverse.map Step.op
  let fields := row.filterMap RowOp.field?
  let last := extent (fields.map Prod.fst)
  let writes := body.steps.map Step.write
  let written := (writes.map RecordReplay.Write.dst).eraseDups
  guard (!written.any fun i => limit == .reg i)
  let result := TerminalWords.summarize p observed written
  let complete : Completion := match TerminalWords.describe p observed finish with
    | some exit => if exit.independent written then .stable exit else .afterRow exit
    | none => .scalar
  let short := do
    let (exit :: rest) ← (fields.map Prod.snd).eraseDups.mapM result | none
    guard (rest.all (· == exit))
    return exit
  let action : Action cursor last ← match complete.stable?,short with
    | some hit,some miss => some (.validate hit (some miss))
    | _,_ =>
      if RecordReplay.replayable writes cursor then
        some (.replay complete short (fitted row (by simpa [row] using body.trace)))
      else complete.stable?.map fun hit => .validate hit short
  if bounded : 0 < stride ∧ stride < 2^63 ∧ last < 2^63 then
    return ⟨back,cursor,view,limit,stride,last,action,bounded⟩
  else none

def plans (p : CheckedProc) (observed : Bool → List Nat) : Std.HashMap Nat Plan :=
  if !p.decl.slots.any (·.ty == .bytes) then {} else
    Std.HashMap.ofList (p.code.toList.zipIdx.filterMap fun (ins,pc) => match ins with
      | .step (.cmp .lt (.reg _) _) .. => (find? p observed pc).map fun plan => (pc,plan)
      | _ => none)

end Vive.Values.RecordValidation
