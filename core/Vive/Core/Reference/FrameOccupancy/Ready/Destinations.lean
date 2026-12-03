-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Ready.Operands

/-! The declared operands suffice to reach an ordinary outcome of a
    destination instruction in the logical machine. The arena proof
    establishes which pools exist and which cells a ticket reserves. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

private def poolKind (kind : Option Layout) : Bool :=
  kind matches some (.pool _) | some (.reference (.destinations _))

def DestinationOperands (row : Facts) : DestinationOp Nat Arg → Prop
  | .prepare _ count => WordOperand row count
  | .claim _ src i => poolKind row[src]!.kind ∧ WordOperand row i
  | .fill src ticket item => poolKind row[src]!.kind ∧ WordOperand row (.reg ticket) ∧ row[item]!.present = some true
  | .cancel src ticket => poolKind row[src]!.kind ∧ WordOperand row (.reg ticket)
  | .finish _ src => poolKind row[src]!.kind

instance (row op) : Decidable (DestinationOperands row op) := by
  cases op <;> unfold DestinationOperands <;> infer_instance

private theorem Matches.pool {i : Nat} (seen : Matches rs inputs row slots) (typed : poolKind row[i]!.kind) :
    ∃ id, arena slots i = .ok id := by
  unfold poolKind at typed
  split at typed
  · obtain ⟨_,read,shape⟩ := seen.operand (.inr (by assumption))
    cases shape
    simp [arena,read,bind,Except.bind,pure,Except.pure]
  · obtain ⟨_,read,shape⟩ := seen.operand (.inr (by assumption))
    cases shape with
    | reference v =>
      cases v
      simp [arena,read,bind,Except.bind,pure,Except.pure]
  · contradiction

theorem Matches.runsDestination (seen : Matches rs inputs row slots) (ok : DestinationOperands row op) :
    ∃ out, runOp policy slots m (.destination op) = .ok out := by
  cases op with
  | prepare _ count =>
    obtain ⟨_,count⟩ := seen.word ok
    simp only [runOp,destinationOp,count,bind,Except.bind]
    split <;> exact ⟨_,rfl⟩
  | claim =>
    obtain ⟨_,view⟩ := seen.pool ok.1
    obtain ⟨_,index⟩ := seen.word ok.2
    simp only [runOp,destinationOp,view,index,bind,Except.bind]
    split <;> exact ⟨_,rfl⟩
  | fill =>
    obtain ⟨_,view⟩ := seen.pool ok.1
    obtain ⟨_,ticket⟩ := seen.word ok.2.1
    obtain ⟨_,item⟩ := seen.live ok.2.2
    simp only [runOp,destinationOp,view,ticket,item,bind,Except.bind]
    exact ⟨_,rfl⟩
  | cancel =>
    obtain ⟨_,view⟩ := seen.pool ok.1
    obtain ⟨_,ticket⟩ := seen.word ok.2
    simp only [runOp,destinationOp,view,ticket,bind,Except.bind]
    exact ⟨_,rfl⟩
  | finish =>
    obtain ⟨_,view⟩ := seen.pool ok
    simp only [runOp,destinationOp,view,bind,Except.bind]
    exact ⟨_,rfl⟩

end Vive.Core.Reference.FrameOccupancy.Composition
