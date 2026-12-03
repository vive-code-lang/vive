-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Local
import Vive.Analysis.WordFacts.Folding
import Vive.Core.Reference.Refusal

/-! Validate substituted word operands and folded instructions by reducing
both sides in the facts of the reached source frame. The independent
copy analysis invalidates a fact when either home is written. -/

namespace Vive.Compiler.Optimization
open Core Reference FrameOccupancy.Composition Correspondence.Frame
open Analysis.WordFacts (foldBin foldCmp folded_word folded_branch)
variable {facts : Point}

private def substitute (f : Arg → Arg) : Op → Op
  | .fromWords d xs => .fromWords d (xs.map f)
  | op => Homes.mapReads f op

private theorem substituted (held : Homes.Holds aliases s) :
    runOp policy s mem (substitute (Homes.original aliases) op) = runOp policy s mem op := by
  have arg a := (Homes.original_reads held a).1
  unfold substitute
  split
  · rename_i d xs
    have list (xs : List Arg) : (xs.map (Homes.original aliases)).mapM (readArg s) = xs.mapM (readArg s) := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons,List.mapM_cons,arg,ih]
    simp only [runOp, List.length_map, List.mapM_toArray, list]
  · exact Homes.run_mapReads arg (fun a => (Homes.original_reads held a).2)

private theorem binary (x : readArg s a = .ok u) (y : readArg s b = .ok v) (eq : foldBin fn a b = some r) :
    readArg s r = .ok (fn.eval u v) := by
  have hit := folded_word (read := fun a => (readArg s a).toOption) (fun _ => rfl)
    (congrArg Except.toOption x) (congrArg Except.toOption y) eq
  cases h : readArg s r <;> simp_all [Except.toOption]

private theorem compare (x : readArg s a = .ok u) (y : readArg s b = .ok v) (eq : foldCmp fn a b = some r) :
    fn.eval u v = r :=
  folded_branch (read := fun a => (readArg s a).toOption) (fun _ => rfl)
    (congrArg Except.toOption x) (congrArg Except.toOption y) eq

private def fold (shape : Thunk Facts) (i : Instr) : Instr :=
  match i with
  | .step (.bin fn d a b) y n =>
    if WordOperand shape.get a ∧ WordOperand shape.get b then
      match foldBin fn a b with
      | some v => .step (.set d v) y n
      | none => i
    else i
  | .step (.cmp fn a b) y n =>
    if WordOperand shape.get a ∧ WordOperand shape.get b then
      match foldCmp fn a b with
      | some take => .jump (if take then y else n)
      | none => if y = n then .jump y else i
    else i
  | .step (.select fn d a b v w) y n =>
    if WordOperand shape.get a ∧ WordOperand shape.get b then
      match foldCmp fn a b with
      | some take => .step (.set d (if take then v else w)) y n
      | none => i
    else i
  | .step (.countZeros side d (.lit x)) y n => .step (.set d (.lit (side.count x))) y n
  | _ => i

private theorem folded (seen : Matches rs args facts.shape.get s) :
    perform (fold facts.shape i) policy s m = perform i policy s m := by
  unfold fold
  split <;> try rfl
  all_goals split <;> try rfl
  all_goals
    rename_i ready
    obtain ⟨u,x⟩ := seen.word ready.1
    obtain ⟨v,y⟩ := seen.word ready.2
    split <;> try rfl
  all_goals
    rename_i hit
    first
    | have result := binary x y hit
      simp only [perform,runOp,x,y,result,pure,Except.pure,bind,Except.bind]
    | have chosen := compare x y hit
      simp only [perform,runOp,x,y,chosen,pure,Except.pure,bind,Except.bind,Except.map]
    | split <;> simp_all [perform,runOp,pure,Except.pure,bind,Except.bind,Except.map]

/-- A guaranteed-success operation ignores its syntactic refusal target. -/
private def route : Instr → Instr
  | .step op y n => .step op y (if op.canTakeFailure then n else y)
  | i => i

private theorem routed : perform (route i) policy s m = perform i policy s m := by
  cases i <;> try rfl
  case step op y n =>
    dsimp only [route,perform]
    cases h : runOp policy s m op with
    | error => rfl
    | ok v =>
      rcases runOp_outcome h with taken | fallible <;> simp [Except.map, *]

def normalized (facts : Point) (i : Instr) : Instr :=
  match i with
  | .step op y n => route <| fold facts.shape (.step (substitute (Homes.original facts.copies.get) op) y n)
  | _ => i

theorem normalize (h : Holds rs facts s) :
    perform (normalized facts i) policy s m = perform i policy s m := by
  obtain ⟨⟨_,seen⟩,aliases⟩ := h
  cases i <;> try rfl
  case step op y n =>
    dsimp only [normalized]
    rw [routed,folded seen]
    simp only [perform,substituted aliases]

def Equivalent (facts : Point) (i j : Instr) :=
  ∀ {rs s policy m}, Holds rs facts s → perform i policy s m = perform j policy s m

theorem Local.rewrite (h : Local m facts j k) (ord : ordinary i) (eq : Equivalent facts i j) :
    Local m facts i k := by
  refine ⟨ord,h.right,?_,?_⟩
  · intro _ _ _ _ known clean
    rw [eq known]
    exact h.step known clean
  · intro _ _ _ _ _ known clean run
    exact h.clean known clean ((eq known).symm.trans run)

/-- First compare the instruction directly. This keeps the copy analysis
lazy for bodies whose operations are already identical after projection. -/
def checkWords (m : Visibility.Mask) (facts : Point) (i j : Instr) : Option (PLift (Local m facts i j)) := do
  if let some h := checkLocal m facts i j then return h
  if ord : ordinary i then
    let source := normalized facts i
    if let some h := checkLocal m facts source j then
      return ⟨h.down.rewrite ord (fun known => (normalize known).symm)⟩
    if same : source = normalized facts j then
      let h ← checkLocal m facts j j
      return ⟨h.down.rewrite ord (fun known => by rw [← normalize (i := i) known,← normalize (i := j) known,← same])⟩
  none

end Vive.Compiler.Optimization
