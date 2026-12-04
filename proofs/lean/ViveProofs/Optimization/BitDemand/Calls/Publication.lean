-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Masks

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

open Vive.Core.BitDemand (OutputUse)
abbrev Changes := Results × List String

private theorem action (s : Changes) (msg : OutputUse) :
    let old := s.1.get! msg.callee
    publish s msg = if added old msg == old then s else (s.1.insert msg.callee (added old msg),msg.callee :: s.2) := by
  unfold added publish
  dsimp only
  split <;> simp_all

theorem extends_at (s : Changes) (msg : OutputUse) (key : String) :
    (publish s msg).1.get! key = if msg.callee = key then added (s.1.get! key) msg else s.1.get! key := by
  rw [action]
  split
  · rename_i same
    split
    · rename_i eq
      rw [←eq]
      exact (eq_of_beq same).symm
    · rfl
  · simp [Std.HashMap.getElem!_insert]
    split <;> simp_all

/-- Each sent request is included in the published exit masks.
Every worker whose exit changes is scheduled for another visit. -/
structure Published (a : Changes) (messages : List OutputUse) (b : Changes) : Prop where
  present : ∀ n, a.1.contains n → b.1.contains n
  grows : Extends a.1 b.1
  grants : ∀ msg ∈ messages, Grants b.1 msg
  keeps : a.2 ⊆ b.2
  wake : ∀ n, a.1.get! n ≠ b.1.get! n → n ∈ b.2
  targets : ∀ n ∈ b.2, n ∈ a.2 ∨ ∃ msg ∈ messages, msg.callee = n

private theorem Published.one (s : Changes) (msg : OutputUse) : Published s [msg] (publish s msg) := by
  constructor
  · intro k has
    rw [action]
    split <;> simp [Std.HashMap.contains_insert,has]
  · intro n ok
    rw [extends_at]
    split
    · rw [returned_added]; exact merge_grows _ _
    · exact .self
  · intro m mem ok
    cases List.mem_singleton.mp mem
    rw [extends_at,if_pos rfl,returned_added]
    exact merge_covers _ _
  · rw [action]
    split <;> simp
  · intro n ne
    rw [action] at *
    split at ne
    · exact (ne rfl).elim
    · rename_i go
      by_cases same : msg.callee = n
      · rw [if_neg go]; exact List.mem_cons.mpr (.inl same.symm)
      · simp [Std.HashMap.getElem!_insert,same] at ne
  · intro n mem
    rw [action] at mem
    split at mem
    · exact .inl mem
    · rcases List.mem_cons.mp mem with rfl|m
      · exact .inr ⟨msg,.head _,rfl⟩
      · exact .inl m

private theorem Published.cons (x : Published a [msg] b) (xs : Published b msgs c) : Published a (msg :: msgs) c := by
  refine ⟨fun k h => xs.present k (x.present k h),x.grows.trans xs.grows,?_,fun _ m => xs.keeps (x.keeps m),?_,?_⟩
  · exact List.forall_mem_cons.mpr ⟨(x.grants msg (.head _)).more xs.grows,xs.grants⟩
  · intro n ne
    by_cases eq : a.1.get! n = b.1.get! n
    · exact xs.wake n (fun h => ne (eq.trans h))
    · exact xs.keeps (x.wake n eq)
  · intro n seen
    rcases xs.targets n seen with old|⟨v,m,eq⟩
    · rcases x.targets n old with old|⟨v,m,eq⟩
      · exact .inl old
      · exact .inr ⟨v,List.mem_cons.mpr (.inl (List.mem_singleton.mp m)),eq⟩
    · exact .inr ⟨v,.tail _ m,eq⟩

theorem publishes (s : Changes) (messages : List OutputUse) : Published s messages (messages.foldl publish s) := by
  induction messages generalizing s with
  | nil =>
    exact ⟨fun _ h => h,.self,by simp,fun _ h => h,fun _ ne => (ne rfl).elim,fun _ m => .inl m⟩
  | cons msg _ ih => exact (Published.one s msg).cons (ih _)

end ViveProofs.Optimization.BitDemand.Calls
