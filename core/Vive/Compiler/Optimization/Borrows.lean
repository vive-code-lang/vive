import Vive.Compiler.Optimization.LoanFlow
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Words
import Vive.Core.Reference.FrameOccupancy.Projection

/-! Validate borrowing through a descriptor, direct projection, omission
of a private reference, and the loan end replacing its local drop. -/

namespace Vive.Compiler.Optimization
open Core Reference Visibility FrameOccupancy.Composition
variable {facts : Point}

private def projectValue (facts : Point) (d : Nat) (loc : Core.Borrows.Location) : Op :=
  if loc.path = {} then
    if WordOperand facts.shape.get (.reg loc.base) then .set d (.reg loc.base) else .scalar d (.copy loc.base)
  else .scalar d (.project loc.base loc.path)

private theorem projection (known : Holds facts s) :
    runOp policy s mem (projectValue facts d loc) = runOp policy s mem (.scalar d (.project loc.base loc.path)) := by
  unfold projectValue
  split <;> try rfl
  rename_i path
  rw [path]
  split
  · rename_i word
    obtain ⟨_,typed⟩ := known.typed
    obtain ⟨v,read,shape⟩ := typed.operand word
    cases shape
    simp only [runOp,readArg,read,scalarResult,Loans.direct,bind,Except.bind,pure,Except.pure]
  · simp only [runOp,scalarResult,Loans.direct]

private def stored : Value → Bool
  | .owner .. | .record .. | .buffer .. | .indexed .. | .compact .. => true
  | _ => false

private def storage : Layout → Bool
  | .owner | .product _ | .choice _ | .buffer _ | .indexed _ | .cursor _ => true
  | _ => false

private theorem typedStorage (typed : Shaped rs k v) (ok : storage k) : stored v := by
  cases typed <;> first | rfl | contradiction

private def whole (facts : Point) (i : Nat) :=
  (Loans.whole facts.loans.get i).filter fun root => facts.shape.get[root]!.kind.any storage

private theorem shared (known : Holds facts s) (hit : whole facts i = some j) :
    ∃ v, liveAt s i = .ok (.reference v) ∧ liveAt s j = .ok v ∧ stored v := by
  obtain ⟨root,ok⟩ := Option.filter_eq_some.mp hit
  obtain ⟨v,ref,base⟩ := Loans.backing known.places root
  cases tag : facts.shape.get[j]!.kind with
  | none => simp [tag] at ok
  | some k =>
    obtain ⟨_,row⟩ := known.typed
    obtain ⟨v',live,typed⟩ := row.operand (.inr tag)
    cases Except.ok.inj (live.symm.trans base)
    exact ⟨v,ref,base,typedStorage typed (by simpa [tag] using ok)⟩

private theorem observedStorage (known : Holds facts s) (rep : Core.Borrows.observeStorage (whole facts) op = some replacement) :
    runOp policy s mem replacement = runOp policy s mem op := by
  unfold Core.Borrows.observeStorage at rep
  split at rep <;> try contradiction
  all_goals
    obtain ⟨j,atRoot,result⟩ := Option.bind_eq_some.mp rep
    cases result
    obtain ⟨v,ref,base,tag⟩ := shared known atRoot
    dsimp only [runOp,readLength,readBuffer,readIndexed,readWords]
    rw [ref,base]
    cases v <;> first | rfl | contradiction

private def projected (facts : Point) : Op → Op
  | .borrow d i path =>
    let loc := Loans.resolve facts.loans.get i path (followValue := true)
    .borrow d loc.base loc.path
  | .scalar d (.project i path) => projectValue facts d (Loans.resolve facts.loans.get i path)
  | .scalar d (.copy i) => projectValue facts d ⟨i,{}⟩
  | op => ((Core.Borrows.observeStorage (whole facts) op).map (Cells.rewrite facts.cells facts.copies)).getD op

private theorem projected_raw (known : Holds facts s) : runOp policy s mem (projected facts op) = runOp policy s mem op := by
  have at_ (i path followValue) := Loans.resolved (i := i) (path := path) known.places followValue
  unfold Loans.value at at_
  unfold projected
  split
  · simp only [runOp,at_]
  · rw [projection known]
    simp only [runOp,scalarResult,at_]
  · rw [projection known]
    simp only [runOp,scalarResult,Loans.direct]
  · cases h : Core.Borrows.observeStorage (whole facts) op with
    | none => rfl
    | some r => exact (Cells.matchesAccess known.cells known.words).trans (observedStorage known h)

private def projectPlaces (facts : Point) : Instr → Instr
  | .step op y n =>
    let op := FieldWords.rewrite facts.fieldWords facts.loans op
    .step (projected facts (Cells.rewrite facts.cells facts.copies (Loans.toCopy facts.loans op))) y n
  | i => i

private theorem projectPlaces_eq : Equivalent facts i (projectPlaces facts i) := by
  intro s policy mem known
  cases i <;> try rfl
  simp only [perform,projectPlaces,projected_raw known,Cells.matchesAccess known.cells known.words,
    Loans.toCopy_eq known.places,FieldWords.rewritten known.fieldWords known.places]

private def place (facts : Point) (src : Nat) (path : PlacePath) :=
  selected facts.records facts.shape.get[src]! path

private theorem access (known : Holds facts s) (pathOK : (place facts src path).isSome) :
    ∃ v, readPlace s src path = .ok v := by
  obtain ⟨k,hit⟩ := Option.isSome_iff_exists.mp pathOK
  obtain ⟨_,shape⟩ := known.typed
  obtain ⟨v,read,_⟩ := shape.projects hit
  exact ⟨v,read⟩

private theorem omitBorrow (removed : Removed m (positions y) facts d) (known : (place facts i path).isSome) :
    Local m positions facts (.step (.borrow d i path) y n) (.jump y) := by
  apply Local.skip removed rfl
  intro s mem policy valid
  obtain ⟨v,read⟩ := access valid known
  exact ⟨.reference v,by funext m; simp [release],by simp only [runOp,read,bind,Except.bind,pure,Except.pure]⟩

private def borrowed (facts : Point) (i : Nat) :=
  (facts.shape.get[i]!.kind matches some (.reference _)) || (Loans.get facts.loans.get i).isSome

private theorem loan (valid : Holds facts s) (known : borrowed facts i) : ∃ v, liveAt s i = .ok (.reference v) := by
  simp only [borrowed,Bool.or_eq_true] at known
  rcases known with known|held
  · obtain ⟨_,typed⟩ := valid.typed
    split at known <;> try contradiction
    rename_i t ref
    obtain ⟨v,live,shape⟩ := typed.operand (.inr ref)
    cases shape
    exact ⟨_,live⟩
  · obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp held
    obtain ⟨v,live,_⟩ := Loans.find valid.places found
    exact ⟨v,live⟩

private theorem loanEnd (known : borrowed facts i) (reached : (m.reveal i).covered (positions y)) :
    Local m positions facts (.step (.drop i) y n) (.step (.endLoans [i]) y z) := by
  refine ⟨rfl,rfl,?_⟩
  intro s t mem policy valid eq
  obtain ⟨v,read⟩ := loan valid known
  simp only [perform,runOp,read,bind,Except.bind,pure,Except.pure,Except.map,
    List.foldl_cons,List.foldl_nil,release,↓reduceIte]
  exact .done ((eq.clear i).widen reached)

private def loanEdit (mask : Hidden) (positions : Positions) (facts : Point) (i j : Instr) : Option (PLift (Local mask positions facts i j)) :=
  match i,j with
  | .step (.borrow d src path) y _,.jump target =>
    if h : y = target ∧ Removed mask (positions y) facts d ∧ (place facts src path).isSome then
      some ⟨by rw [←h.1]; exact omitBorrow h.2.1 h.2.2⟩
    else none
  | .step (.drop k) y _,.step (.endLoans [l]) dst _ =>
    if h : y = dst ∧ k = l ∧ borrowed facts k ∧ (mask.reveal k).covered (positions y) then
      some ⟨by rw [←h.1,←h.2.1]; exact loanEnd h.2.2.1 h.2.2.2⟩
    else none
  | _,_ => none

private def canonical (facts : Point) (i : Instr) := normalized facts (projectPlaces facts i)

private theorem canonical_eq (i : Instr) : Equivalent facts i (canonical facts i) :=
  fun known => (projectPlaces_eq known).trans (normalize known).symm

def checkPlaces (m : Hidden) (positions : Positions) (facts : Point) (i j : Instr) : Option (PLift (Local m positions facts i j)) := do
  if let some h := loanEdit m positions facts i j then return h
  checkCanonical m positions facts (canonical facts) canonical_eq i j

end Vive.Compiler.Optimization
