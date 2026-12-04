-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Motion.Update

/-! The actual lexical declarations and their updates run without
    uninitialized reads, preserve the ordinary frame, and establish
    the equations required by the next physical label. -/
namespace ViveProofs.Renderer.Views.Motion
open Vive C.Views C.Views.Motion
open C.Scalar (Expr Place)
open C.Scalar.Motion (Need Memo)
variable {vars : Vars} {s t : Slots} {n d : Need}

structure Retains (vars : Vars) (before after : Slots) : Prop where
  space : vars.length ≤ after.size
  ordinary : ∀ (i : Nat), i < vars.length → after[i]? = before[i]?
  loans : ∀ {i : Nat} {k x}, after[i]? = some (some (.loan k x)) → before[i]? = some (some (.loan k x))

theorem Retains.refl (room : vars.length ≤ s.size) : Retains vars s s :=
  ⟨room,fun _ _ => rfl,fun got => got⟩

theorem Retains.trans (left : Retains vars s t) (right : Retains vars t u) : Retains vars s u :=
  ⟨right.space,fun i h => (right.ordinary i h).trans (left.ordinary i h),fun got => left.loans (right.loans got)⟩

theorem fresh (size : vars.length ≤ s.size) (n : Nat) :
    Retains vars s (s.extract 0 vars.length ++ Array.replicate n none) := by
  have len : (s.extract 0 vars.length).size = vars.length := by simp [Nat.min_eq_left size]
  have keep (i) (h : i < vars.length) :
      (s.extract 0 vars.length ++ Array.replicate n none)[i]? = s[i]? := by
    rw [Array.getElem?_append_left (by rwa [len])]
    simp [Array.getElem?_extract,Nat.min_eq_left size,h]
  refine ⟨by simp [len],keep,?_⟩
  intro i k x got
  by_cases ix : i < vars.length
  · rwa [keep i ix] at got
  · rw [Array.getElem?_append_right (by rw [len]; omega),Array.getElem?_replicate] at got
    split at got <;> cases got

theorem private_write (room : vars.length ≤ s.size) (key : vars.length ≤ j) (bound : j < s.size) :
    Retains vars s (s.set! j (some (.word v))) := by
  refine ⟨by simpa using room,?_,?_⟩
  · intro i h
    simp [show j ≠ i by omega]
  · intro i k x h
    by_cases eq : j = i
    · subst i; simp [bound] at h
    · simpa [eq] using h

variable {b : Batch} {keys : List Place}

theorem setup (rule : b.bounds vars n) (facts : Facts vars n s) (size : vars.length ≤ s.size) :
    let t := b.initial vars s
    Facts vars n t ∧ Retains vars s t ∧ (∀ k ∈ b.keys, vars.length ≤ addr vars k ∧ addr vars k < t.size) := by
  rcases rule with ⟨pos,initial_,regular⟩
  cases mode : b.start
  · simp [mode] at initial_
    simp only [Batch.initial,mode,Bool.false_eq_true,↓reduceIte]
    refine ⟨facts,.refl size,?_⟩
    intro k in_
    obtain ⟨m,hit,rfl⟩ := initial_ k in_
    obtain ⟨x,read,_⟩ := (facts.saved m hit).value
    exact ⟨(pos _ in_).1,present (extract read)⟩
  · simp [mode] at initial_
    simp only [Batch.initial,mode,↓reduceIte]
    have holds := fresh size b.count
    refine ⟨⟨?_,by simp [initial_]⟩,holds,?_⟩
    · intro p hp
      obtain ⟨x,hx⟩ := facts.inputs p hp
      exact ⟨x,(agrees (holds.ordinary _ (origin (regular p hp)))).trans hx⟩
    · simpa [Nat.min_eq_left size] using pos

private theorem sequence (xs : List Write) (checked : C.Scalar.Motion.Batch keys (addr vars) d n (xs.map Write.action))
    (listed : ∀ x ∈ xs, x.key ∈ keys) (facts : Facts vars n s) (size : vars.length ≤ s.size)
    (bounds : ∀ k ∈ keys, vars.length ≤ addr vars k ∧ addr vars k < s.size) :
    ∃ t, xs.foldlM (fun st x => x.apply vars st) s = some t ∧ Facts vars d t ∧ Retains vars s t := by
  induction xs generalizing s n with
  | nil => cases checked with
    | done enough => exact ⟨_,rfl,Renderer.Motion.enough enough facts,.refl size⟩
  | cons x xs ih => cases checked with
    | more rule rest =>
      have key := listed x (.head _)
      obtain ⟨k,h⟩ := bounds _ key
      obtain ⟨v,step,after_⟩ := updated rule facts (fun i h => (bounds i h).1) key h
      have kept := private_write (v:=v) size k h
      obtain ⟨t,run_,last,retain⟩ := ih rest (fun i h => listed i (.tail _ h)) after_ kept.space (by simpa using bounds)
      exact ⟨t,by rw [List.foldlM_cons,step]; exact run_,last,kept.trans retain⟩

theorem execute_batch (rule : ValidBatch b vars n d) (facts : Facts vars n s) (size : vars.length ≤ s.size) :
    ∃ t, b.run vars s = some t ∧ Facts vars d t ∧ Retains vars s t := by
  obtain ⟨start_,kept,bounds⟩ := setup rule.1 facts size
  obtain ⟨t,run_,last,rest⟩ := sequence _ rule.2 (fun _ h => List.mem_map_of_mem h) start_ kept.space bounds
  exact ⟨t,run_,last,kept.trans rest⟩

end ViveProofs.Renderer.Views.Motion
