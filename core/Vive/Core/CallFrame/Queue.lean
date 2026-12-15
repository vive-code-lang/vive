-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas

/-! Forwarding keeps visited positions marked. Rechecking removes a
    claim when popped so its callers can request it again. -/
namespace Vive.Core.CallFrame.Scheduling

abbrev Agenda (α : Type) [BEq α] [Hashable α] := List α × Std.HashSet α

variable {α : Type} [BEq α] [Hashable α]

@[inline] def send (s : Agenda α) (key : α) : Agenda α :=
  let (prior,known) := s.2.containsThenInsert key
  (if prior then s.1 else key :: s.1,known)

/-- Mark each pending or visited item exactly once. -/
structure Synced (s : Agenda α) (seen : List α := []) : Prop where
  distinct : (seen ++ s.1).Nodup
  queued : ∀ x, x ∈ s.2 ↔ x ∈ seen ++ s.1

variable {s : Agenda α} {k : α} {ks seen : List α} {q : Std.HashSet α}

theorem Synced.visit (ok : Synced (k :: ks,q) seen) : Synced (ks,q) (k :: seen) :=
  ⟨List.perm_middle.nodup_iff.mp ok.distinct,fun x => (ok.queued x).trans List.perm_middle.mem_iff⟩

variable [LawfulBEq α]

theorem Synced.initial (ok : ks.Nodup) : Synced (ks,.ofList ks) :=
  ⟨ok,fun _ => by simp [Std.HashSet.mem_iff_contains]⟩

theorem Synced.pop (s : Synced (k::ks,q)) : Synced (ks,q.erase k) := by
  obtain ⟨no,tail_⟩ := List.nodup_cons.mp s.distinct
  refine ⟨tail_,fun x=>?_⟩
  have know : x ∈ q ↔ x = k ∨ x ∈ ks := (s.queued x).trans List.mem_cons
  by_cases eq : k = x
  · subst x; simp [no]
  simp [Std.HashSet.mem_erase,eq,Ne.symm eq,know]

theorem Synced.batch (ok : Synced s seen) (xs : List α) :
    let out := xs.foldl send s
    Synced out seen ∧ (∀ x, x ∈ out.2 ↔ x ∈ xs ∨ x ∈ s.2) ∧ out.1.length ≤ s.1.length + xs.length := by
  induction xs generalizing s with
  | nil => simp [ok]
  | cons k ks ih =>
    have one (x) : x ∈ (send s k).2 ↔ x = k ∨ x ∈ s.2 := by
      simp only [send,Std.HashSet.containsThenInsert_snd,Std.HashSet.mem_insert,beq_iff_eq]
      exact or_congr eq_comm Iff.rfl
    have step : Synced (send s k) seen := by
      by_cases hit : k ∈ s.2
      · have same : (send s k).1 = s.1 := by simp [send,←Std.HashSet.mem_iff_contains,hit]
        refine ⟨by rw [same]; exact ok.distinct,fun x => ?_⟩
        rw [one,same,←ok.queued]
        exact or_iff_right_of_imp (fun eq => eq.symm ▸ hit)
      · have more : (send s k).1 = k :: s.1 := by simp [send,←Std.HashSet.mem_iff_contains,hit]
        refine ⟨?_,fun x => ?_⟩
        · rw [more,List.perm_middle.nodup_iff,List.nodup_cons]
          exact ⟨mt (ok.queued k).mpr hit,ok.distinct⟩
        · rw [one,more,List.perm_middle.mem_iff,List.mem_cons,ok.queued]
    have size : (send s k).1.length ≤ s.1.length+1 := by simp only [send,Std.HashSet.containsThenInsert_fst]; split <;> simp
    rw [List.foldl_cons,List.length_cons]
    obtain ⟨post,many,more⟩ := ih step
    exact ⟨post,fun x => by rw [many,one,List.mem_cons,or_assoc,or_left_comm],by omega⟩

end Vive.Core.CallFrame.Scheduling
