-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Outcome

/-! The public group keeps external identities and unrelated
    storage intact. Finishing its fresh private arena removes
    precisely that arena from the store. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Claim (Request)
open Cancellation (put)
variable {x : Input}

theorem Outcome.size (h : Outcome act x base clones flag (.returned ok slots) m last) : slots.size = 4 := by
  generalize eq : Machine.Stop.returned ok slots = obj at h
  cases h <;> obtain ⟨_,rfl⟩ := Machine.Stop.returned.inj eq <;> rfl

theorem Linked.executed (l : Linked source p q) (given : Supply l x oracle load)
    (valid : l.valid x.prepared) (old : live x (load h) clones flag)
    (run : Provider.Execution p x.policy oracle (Machine.frame q x.args) [] x.memory h out mem k) :
    ∃ ok slots, Lane.ReturnsAs out ok slots ∧ Outcome l.act x (load h) clones flag (.returned ok slots) mem (load k) := by
  have outcome := l.returns given valid old ⟨_,run,rfl⟩
  obtain ⟨ok,slots,eq⟩ := outcome.returned
  rw [eq] at outcome
  rw [←outcome.size] at eq
  exact ⟨ok,slots,SharedCell.reveal eq,outcome⟩

theorem Outcome.tokens (h : Outcome act x base clones flag stop m last) (old : live x base clones flag) :
    (∀ key_, Cancellation.count last.tokens key_ = Cancellation.count base.tokens key_) ∧
    (∀ key_, key_ ≠ x.token → last.tokens key_ = base.tokens key_) := by
  cases h <;> try exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  constructor
  · intro id_
    by_cases eq : id_ = x.token
    · subst id_
      unfold live at old
      simp [signaled,put,Cancellation.count,old,token]
    · simp [signaled,put,Cancellation.count,eq]
  · exact fun _ no => by simp [signaled,put,no]

private theorem asked : (Reference.request policy mem n).2.arenas = mem.arenas := by
  unfold Reference.request; split <;> rfl

theorem Outcome.arenas {i : Nat} (h : Outcome act x base clones flag stop mem last) (fresh : x.memory.arenas[x.pool]? = none) :
    mem.arenas[i]? = x.memory.arenas[i]? := by
  cases h with
  | disabled _ | decline _ => rfl
  | direct _ _ => simp only [Input.direct,asked]
  | denied _ _ _ => simp only [SharedCell.dispose,Input.allocate,asked]; rfl
  | @complete _ t _ _ _ _ trace _ =>
    have pool : t.pool = x.pool := trace.shape.2.1
    by_cases eq : x.pool = i
    · subst i; simp [SharedCell.dispose,retire,pool,fresh]
    · have old := trace.other (pool := i) (Ne.symm eq)
      simp only [SharedCell.dispose,retire,Std.HashMap.getElem?_erase,pool,beq_iff_eq,if_neg eq,old]
      simp only [Input.prepared,Input.pending,Std.HashMap.getElem?_insert,beq_iff_eq,if_neg eq,Input.allocate,asked]
      rfl

end Vive.Core.Reference.Library.TaskGroup.Group
