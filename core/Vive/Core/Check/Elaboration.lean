-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Call
import Vive.Core.Check.WorkingSlots
import Vive.Core.Check.MatchCalls
import Vive.Core.Check.Elaboration.Calls

namespace Vive.Core.Check.Elaboration

structure Body where
  decl : Proc
  places : PlaceOperands.Plan := {}
  calls : Std.TreeMap Nat (Op × Continuation) := {}
  prelude : Nat := 0

def Body.callAt (body : Body) (pc : Nat) :=
  if pc < body.prelude then none else body.calls[pc-body.prelude]?

/-- Byte literals are read-only views. Value operands of byte operations
    use the same interned descriptor as call arguments. -/
def byteLiteralOperands (line : Line) : List Nat :=
  let views := match line.words.head? with
    | some "bytes.len" | some "bytes.load" | some "bytes.read" | some "bytes.window" | some "borrow.place" => [2]
    | some "bytes.equal" => [2,3]
    | _ => []
  views.filter fun i => line.words[i]?.any ByteLiterals.quoted

def needsPreparation (d : Proc) (results : MatchResults) :=
  results.originals?.isSome || d.priorityFields?.isSome || d.body.any (fun l => l.words.head? == some "call" || l.words.head? == some "view.open" ||
    PlaceOperands.relevant d l || !(byteLiteralOperands l).isEmpty)

/-- A continuation word can make the entire projected path one token.
    Preserve the same declared receiver in either spelling. -/
def Builder.loanRoot? (b : Builder) (line : Line) : Option Nat :=
  match line.words with
  | "borrow.place" :: _ :: root :: _ :: _ => b.position? root
  | ["borrow.place",_,path] => do
    let (name,fields) ← FieldProjection.path? path
    b.position? (FieldProjection.receiver (fun n => (b.position? n).isSome) name fields).1
  | _ => none

/-- A shared field address bound before a choice can serve later
    projections until a call transfers the input. -/
def Builder.entryLoans (b : Builder) (d : Proc) : Builder :=
  let early := !b.before.isEmpty && b.before.all fun line =>
    (b.loanRoot? line).any d.requiredReadOnly.contains
  let remember (refs : Std.HashMap (List String) String) (l : Line) :=
    refs.insert (l.words.drop 2) l.words[1]!
  {b with entryFields := if early then b.before.foldl remember b.entryFields else b.entryFields
          initializers := if early then b.initializers ++ b.before else b.initializers
          before := if early then #[] else b.before}

/-- Elaborate the operands of one instruction against the declarations
    and the temporaries established so far. -/
def prepareLine (p : Program) (scope : ProcedureScope) (methods : MethodLookup) (d visible : Proc)
    (matchResults : Std.HashSet String) (b : Builder) (pc : Nat) (line : Line)
    (frames : Frames visible d := .ofProc visible d) : Result Builder := do
  if let some invocation ← line.content.call? then
    return ← prepareCall p scope methods d visible b line pc invocation matchResults frames
  let mut b := b
  let mut resolved := line
  for i in byteLiteralOperands line do
    let (updated,name) ← b.literal d line line.words[i]!
    b := updated
    resolved := {resolved with content := resolved.words.set i name}
  let (places,line) ← PlaceOperands.operation p.records d resolved b.toBuilder frames.declared
  return (({b with toBuilder := places} : Builder).entryLoans d).addLine line

/-- Visit each instruction at its own PC, stopping at the first error. -/
@[inline] def foldLines (lines : Array Line) (initial : α) (read : α → Nat → Line → Result α) : Result α := do
  let mut current := initial
  for h : pc in [:lines.size] do
    current ← read current pc lines[pc]
  return current

/-- Once all continuation labels have positions, reissue each immutable
    field address where a call returns its whole input. The ordinary
    lifetime pass preserves the address on a path that skips the call. -/
def Builder.loanReturns (b : Builder) (d : Proc) (starts : Array Nat) (pc : Nat) :
    List (Nat × List Nat) := Id.run do
  if pc + 1 != d.body.size || b.calls.isEmpty || b.entryFields.isEmpty then return []
  let roots := b.initializers.filterMap b.loanRoot?
  let labels := Std.HashMap.ofList d.labels
  let target (label : String) : List Nat := (labels[label]?.bind (starts[·]?)).toList
  -- A join can retain a field loan issued on a different path. Skip
  -- renewal only in a straight-line exit with no further field use.
  let joins := Std.HashSet.ofList (d.labels.filterMap fun (_,j) => starts[j]?)
  let mut needed := Array.replicate b.lines.size false
  for k in [:b.lines.size] do
    let i := b.lines.size - 1 - k
    let live := match b.lines[i]!.words with
      | "return" :: _ | "fault" :: _ => false
      | words => joins.contains (i+1) || needed[i+1]?.getD false ||
          words.any (fun word => FieldProjection.isActual word || labels.contains word)
    needed := needed.set! i live
  let mut pcs : Std.TreeMap Nat (List Nat) := {}
  for (i,(op,edge)) in b.calls do
    if let .call _ _ args _ := op then
      let renew := args.filter fun j => roots.contains j && !(b.slots[j]!.ty matches .ref _)
      unless renew.isEmpty do
        let edges := match edge with
          | .branch yes no => target yes ++ target no
          | .target yes => target yes
          | .otherwise no => (i + 1) :: target no
          | .next | .propagate => [i + 1]
        for j in edges do
          if needed[j]?.getD false then pcs := pcs.insert j (renew ++ pcs[j]?.getD [])
  return pcs.toList.reverse

def Builder.fieldLoans (b : Builder) (roots : List Nat) : Array Line :=
  b.initializers.filter fun l => (b.loanRoot? l).any roots.contains

def shiftCalls (calls : Std.TreeMap Nat (Op × Continuation)) (cut size : Nat) : Std.TreeMap Nat (Op × Continuation) :=
  calls.foldl (init := ({} : Std.TreeMap Nat (Op × Continuation))) fun t i op =>
    t.insert (if i < cut then i else i + size) op

/-- A jump to the insertion point must enter the new prelude.
    The call at that point moves with its instruction. -/
def Builder.reissue (b : Builder) (starts : Array Nat) (point : Nat × List Nat) : Builder × Array Nat :=
  let cut := min point.1 b.lines.size
  let refs := b.fieldLoans point.2
  let lines := b.lines.extract 0 cut ++ refs ++ b.lines.extract cut b.lines.size
  let index := starts.map fun i => if i ≤ cut then i else i + refs.size
  ({b with lines, calls := shiftCalls b.calls cut refs.size},index)

def Builder.schedule (b : Builder) (d : Proc) (starts : Array Nat) (pc : Nat) : Builder × Array Nat :=
  (b.loanReturns d starts pc).foldl (fun pair point => pair.1.reissue pair.2 point) (b,starts)

theorem Builder.schedule_inv (P : Builder → Array Nat → Prop) (init : P b xs)
    (step : ∀ b xs pc, P b xs → P (b.reissue xs pc).1 (b.reissue xs pc).2) :
    P (b.schedule d xs n).1 (b.schedule d xs n).2 := by
  unfold Builder.schedule
  generalize b.loanReturns d xs n = edges
  induction edges generalizing b xs with
  | nil => exact init
  | cons pc more ih => exact ih (step b xs pc init)

theorem Builder.schedule_frame {b : Builder} :
    (b.schedule d xs n).1.toBuilder = b.toBuilder := by
  apply Builder.schedule_inv (fun next _ => next.toBuilder = b.toBuilder) rfl
  exact fun _ _ _ keep => keep

/-- Record the start of each emitted span for resolving its labels. -/
def prepareLines (p : Program) (scope : ProcedureScope) (methods : MethodLookup) (d : Proc)
    (matchResults : Std.HashSet String) : Result (Builder × Array Nat) :=
  let visible := ValueInputs.bodyScope d
  let initial := Builder.initial visible
  let frames := Frames.ofBody d (.fromNames visible initial.slots initial.positions) rfl
  foldLines d.body (initial,#[]) fun (b,starts) pc line => do
    let starts := starts.push b.lines.size
    let b ← problemAt line.location (prepareLine p scope methods d visible matchResults b pc line frames)
    return b.schedule d starts pc

def Builder.conflict? (b : Builder) (d : Proc) : Option String :=
  let reserved := fun (test : String → Bool) =>
    d.slots.any (test ·.name) || d.body.any (fun l => l.words.any test)
  if (!b.wordLiterals.isEmpty || !b.byteLiterals.data.isEmpty) && reserved ScalarInputs.isLiteralSlot then
    some "reserved call literal name in procedure"
  else if b.discards && reserved ("unused result ".isPrefixOf ·) then
    some "reserved discarded result name in procedure"
  else if b.viewInputs && reserved ("element loan ".isPrefixOf ·) then
    some "reserved call loan name in procedure"
  else none

def Builder.finish (b : Builder) (d : Proc) (originals : List Slot) (starts : Array Nat) : PlaceOperands.Expansion :=
  let labels := d.labels.map fun (label,pc) =>
    (label,b.initializers.size + starts[pc]?.getD (b.lines.size + (pc - d.body.size)))
  PlaceOperands.finish {d with labels,locals := originals} b.toBuilder (b.initializers ++ b.lines)

def Builder.validate (b : Builder) (p : Program) (d : Proc) (out : PlaceOperands.Expansion) : Result Unit := do
  if let some problem := b.conflict? d then throw problem
  checkIssued p out.decl out.added

/-- Relocate every labelled position. The proof reader distinguishes its
    observation sites from the control labels used to prepare operands. -/
@[inline] def prepareWithLabels (p : Program) (scope : ProcedureScope) (methods : MethodLookup) (d : Proc)
    (matchResults : MatchResults) (control? : Option (String → Bool)) : Result Body := do
  unless needsPreparation d matchResults do return {decl := d}
  let code := control?.elim d fun keep => {d with labels := d.labels.filter fun label => keep label.1}
  let (b,starts) ← prepareLines p scope methods code matchResults.names
  let places ← b.toBuilder.priorityPlaces p.records d
  let b := {b with toBuilder := places}
  let out := b.finish d (matchResults.originals d) starts
  (b.validate p d out).mapError fun why => s!"{d.location}: {why}"
  return ⟨out.decl,b.plan,b.calls,b.initializers.size⟩

def prepare (p : Program) (scope : ProcedureScope) (methods : MethodLookup) (d : Proc)
    (matchResults : MatchResults) : Result Body :=
  prepareWithLabels p scope methods d matchResults none

end Vive.Core.Check.Elaboration
