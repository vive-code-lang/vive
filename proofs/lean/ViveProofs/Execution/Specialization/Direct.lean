-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Clone
import ViveProofs.Diagnostics.KeySources.Blocks

/-! The generated key traversal has one structural spelling. It orders the word containing the integer bits. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open Diagnostics.KeySources (Block atPC)

/-- The permitted spelling test inspects only the left operand of a word comparison. -/
def accepted (name : String → Bool) (ws : List String) :=
  !heads.contains (ws.headD "") || match ws with
    | "value.cmp" :: _ :: a :: _ :: _ => name a
    | _ => false

theorem accepted_iff : accepted fn ws ↔ Ground (fun n => fn n = true) ws := by
  unfold accepted
  rw [Bool.or_eq_true_iff]
  by_cases special : ws.headD "" ∈ heads
  · simp only [List.contains_iff_mem.mpr special,Bool.not_true,Bool.false_eq_true,false_or]
    constructor
    · intro h
      split at h <;> first | contradiction | exact Ground.order h
    intro ready
    obtain ⟨_,_,_,_,rfl,w⟩ := ready special
    exact w
  exact iff_of_true (.inl (by simpa using special)) (Ground.plain special)

instance {pred : String → Prop} [DecidablePred pred] : Decidable (Ground pred ws) :=
  decidable_of_iff (accepted (fun n => decide (pred n)) ws = true) (by rw [accepted_iff]; simp)

private def clear (parts_ : List Block) (allowed : String → Bool) := (parts_.flatMap Prod.snd).all (accepted allowed)

def PreparedKeys (d : Proc) := Grounded d ∧ Working.Registered d

private theorem blocks (ok : clear parts_ allow) (legal : ∀ n, allow n = true → WordSlot (args++locals) n) :
    PreparedKeys (Keys.fromBlocks name origin args locals outs parts_) := by
  refine ⟨?_,List.nil_subset _⟩
  intro row mem
  obtain ⟨pc,at_⟩ := Array.mem_iff_getElem?.mp mem
  obtain ⟨ws,hit,rfl⟩ := atPC at_
  exact (accepted_iff.mp (List.all_eq_true.mp ok _ (List.mem_of_getElem? hit))).mono legal

private theorem plainBlocks (ok : clear parts_ (fun _ => false)) : PreparedKeys (Keys.fromBlocks name origin args locals outs parts_) :=
  blocks ok (by intros; contradiction)

theorem owned (k read ty name) : PreparedKeys (Keys.owned k read ty name) := by
  unfold Keys.owned
  dsimp only [Id.run,pure,Id.instMonad]
  apply plainBlocks
  cases k <;> rfl

theorem integer_worker (k d name) : PreparedKeys (Keys.integerTraversal k d name) := by
  unfold Keys.integerTraversal
  dsimp only [Id.run,pure,Id.instMonad]
  cases d.rep.signed <;> cases k
  all_goals first
    | exact plainBlocks rfl
    | apply blocks (allow:=fun l => l == "leftBits") rfl
  all_goals
    intro n h
    cases eq_of_beq h
    exact List.Mem.tail _ (.tail _ (.tail _ (.tail _ (.head _))))

private theorem record_body (good : first.all (accepted ok)) (xs : List α) (f : α → List (List String))
    (each : ∀ x, (f x).all (accepted ok)) : clear [("entry",first ++ xs.flatMap f),("done",[["return","ok"]])] ok := by
  simp only [clear,List.flatMap_cons,List.flatMap_nil,List.all_append,good,Bool.true_and]
  have rest : (xs.flatMap f).all (accepted ok) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons,List.all_append,each,ih,Bool.and_self]
  rw [rest]
  rfl

theorem record_worker (k r ts name) : PreparedKeys (Keys.recordTraversal k r ts name) := by
  unfold Keys.recordTraversal
  dsimp only [Id.run,pure,Id.instMonad]
  apply plainBlocks
  cases (k == .foldRef) <;> exact record_body rfl _ _ (fun _ => rfl)

end ViveProofs.Execution.Specialization
