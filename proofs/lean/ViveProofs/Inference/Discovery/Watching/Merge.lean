-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Watching.Flags
import ViveProofs.Inference.Discovery.Watching.Events

/-! After merging unknown classes, the surviving root has every
    reader of either original class, even when the surviving
    root belonged to a temporary created by a body scan. -/

namespace ViveProofs.Inference.Discovery.Watching

open Vive.Surface Vive.Surface.Elaboration
open Unification

open PrivateInputs (Watch Agenda Pending)

def Includes (a b : Readers) := ∀ k, k ∈ a → k ∈ b

def Follows (a : Agenda) (next : Option Var) (deps : Readers) :=
  match next with
  | none => ∀ k, k ∈ deps → k ∈ a.todo
  | some r => ∃ more, a.watch[r]? = some more ∧ Includes deps more

theorem Follows.weaken (h : Follows a next more) (sub : Includes deps more) : Follows a next deps := by
  cases next with
  | none => exact fun _ mem => h _ (sub _ mem)
  | some r =>
    obtain ⟨all,hit,ok⟩ := h
    exact ⟨all,hit,fun k mem => ok k (sub k mem)⟩

theorem Follows.same {r : Var} (hit : a.watch[r]? = some deps) : Follows a (some r) deps :=
  ⟨deps,hit,fun _ h => h⟩

structure Signal (before after : Agenda) (event : Update) : Prop where
  current : after.current = before.current
  todo : before.todo ⊆ after.todo
  flags : Scheduled before → Scheduled after
  readers : Scheduled before → ∀ r deps, before.watch[r]? = some deps → Follows after (revise event (some r)) deps

theorem Signal.refl (a : Agenda) : Signal a a .unchanged := ⟨rfl,fun _ h => h,id,fun _ _ _ h => .same h⟩

private theorem folded (xs : List Nat) (r : Readers) (i : Nat) :
    i ∈ xs.foldl (fun s k => s.insert k) r ↔ i ∈ xs ∨ i ∈ r := by
  induction xs generalizing r with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    rw [Std.HashSet.mem_insert,beq_iff_eq,List.mem_cons,eq_comm (a := x),or_left_comm,or_assoc]

private theorem union_iff (a b : Readers) (i : Nat) : i ∈ a ∪ b ↔ i ∈ a ∨ i ∈ b := by
  change i ∈ b.fold (fun s k => s.insert k) a ↔ _
  rw [Std.HashSet.fold_eq_foldl_toList,folded,Std.HashSet.mem_toList,or_comm]

private def collect (w : Watch) (p c : Var) (readers : Readers) :=
  (w.erase c).alter p (fun dst => some (dst.getD {} ∪ readers))

private theorem merged (a : Agenda) (dst child : Var) {i : Var} (has : a.watch[child]? = some waiters)
    (known_ : a.watch[i]? = some ds) :
    Follows {a with watch := collect a.watch dst child waiters} (revise (.joined dst child) (some i)) ds := by
  let all := (a.watch.erase child).getD dst {} ∪ waiters
  have installed : (collect a.watch dst child waiters)[dst]? = some all := by
    simp [collect,all,Std.HashMap.getD_eq_getD_getElem?]
  simp only [revise,Option.some.injEq]
  split
  · rename_i eq
    subst i
    cases Option.some.inj (has.symm.trans known_)
    exact ⟨_,installed,fun k mem => (union_iff ..).mpr (.inr mem)⟩
  · rename_i ne
    by_cases eq : dst = i
    · subst i
      have readers : (a.watch.erase child).getD dst {} = ds := by
        simp [Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_erase,Ne.symm ne,known_]
      exact ⟨_,installed,fun k mem => (union_iff ..).mpr (.inl (by rwa [readers]))⟩
    · apply Follows.same
      simp [collect,Std.HashMap.getElem?_alter,Std.HashMap.getElem?_erase,eq,Ne.symm ne,known_]

theorem joined (p : Pending old) (dst child : Var) : Signal p.queue (p.join dst child).queue (.joined dst child) := by
  unfold Pending.join
  dsimp only
  split
  · rename_i missing
    refine ⟨rfl,fun _ h => h,id,?_⟩
    intro flag i ds hit
    have ne : i ≠ child := by rintro rfl; rw [missing] at hit; cases hit
    simpa only [revise,Option.some.injEq,if_neg ne] using Follows.same hit
  · rename_i ds hit
    exact ⟨rfl,fun _ h => h,id,fun _ _ _ known_ => merged p.queue dst child hit known_⟩

end ViveProofs.Inference.Discovery.Watching
