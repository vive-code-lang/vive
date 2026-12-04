-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Affine.Check

/-! The column preheader loads its inputs in order. On entry to
    the loop its test witnesses are available at every later
    point whose protected operands still match. -/
namespace ViveProofs.Renderer.Views.Affine
open Vive C.Views C.Views.Affine
variable {g : Guard} {vars : Vars} {base s : Slots} {n : UInt64}

def Available (vars : Vars) (s : Slots) (keys : List Key) := ∀ k ∈ keys, ∃ x, k.get vars s = some x

def Ready (g : Guard) (vars : Vars) (s : Slots) := Available vars s (.slot g.cursor::g.kept)

structure Active (g : Guard) (vars : Vars) (s : Slots) (n : UInt64) : Prop where
  size : g.count.get vars s = some n
  positive : g.positive → n ≠ 0
  live : Available vars s g.kept
  known : ∀ x ∈ g.spans, x.run vars s n = some true

def Stable (g : Guard) (vars : Vars) (base s : Slots) := ∀ k ∈ g.kept, k.get vars s = k.get vars base

theorem Stable.refl : Stable g vars base base := fun _ _ => rfl
theorem Stable.trans (h : Stable g vars base s) (step : Stable g vars s u) : Stable g vars base u :=
  fun key mem => (step key mem).trans (h key mem)

theorem Stable.count (h : Stable g vars base s) : g.count.get vars s = g.count.get vars base := by
  cases eq : g.count with
  | number _ => rfl
  | slot p => exact h (.slot p) (by simp [Guard.kept,eq,Limit.keys])

theorem activeSize {p : Loop} (h : Active p.toGuard vars s n) (nz : p.nonzero) : n ≠ 0 := by
  rcases Bool.or_eq_true_iff.mp nz with test|ns
  · exact h.positive test
  · have read := h.size
    cases v : p.count <;> simp [v,Limit.get] at ns read
    rw [←read]; assumption

private theorem term {x : C.Views.Affine.Term} (h : Available vars s x.keys) : ∃ b, x.run vars s n = some b := by
  cases x with
  | minimum e =>
    obtain ⟨v,v_⟩ := h (.length e.view) (by simp [Term.keys])
    simp [Term.run,extent,v_]
  | base e k =>
    obtain ⟨v,v_⟩ := h (.length e.view) (by simp [Term.keys])
    obtain ⟨u,u_⟩ := h (.slot k) (by simp [Term.keys])
    simp [Term.run,extent,v_,u_]
  | travel span =>
    obtain ⟨v,v_⟩ := h (.length span.view) (by simp [Term.keys])
    cases e : span.base with
    | none => simp [Term.run,extent,origin,e,v_]
    | some k =>
      obtain ⟨u,u_⟩ := h (.slot k) (by simp [Term.keys,e])
      simp [Term.run,extent,origin,e,v_,u_]

private theorem reads {xs : List C.Views.Affine.Term} (hs : Available vars s (xs.flatMap Term.keys)) :
    ∃ ok, terms vars s n xs = some ok ∧ (ok → ∀ t ∈ xs, t.run vars s n = some true) := by
  induction xs with
  | nil => exact ⟨true,rfl,by simp⟩
  | cons t ts ih =>
    obtain ⟨b,hb⟩ := term (n:=n) (x:=t) (fun k h => hs k (by simp [h]))
    cases b
    · exact ⟨false,by simp [terms,hb],by simp⟩
    · obtain ⟨v,read,all_⟩ := ih (fun k h => hs k (List.mem_append_right _ h))
      exact ⟨v,by simp [terms,hb,read],fun ok => List.forall_mem_cons.mpr ⟨hb,all_ ok⟩⟩

theorem open_ (ready : Ready g vars s) : g.open? vars s = some none ∨
    ∃ n, g.open? vars s = some (some n) ∧ (Key.slot g.cursor).get vars s = some 0 ∧ Active g vars s n := by
  obtain ⟨i,idx⟩ := ready _ (.head _)
  have kept : Available vars s g.kept := fun k mem => ready k (.tail _ mem)
  have size : ∃ n, g.count.get vars s = some n := by
    cases e : g.count with
    | number n => exact ⟨n,rfl⟩
    | slot k => exact kept (.slot k) (by simp [Guard.kept,Limit.keys,e])
  obtain ⟨n,count⟩ := size
  unfold Guard.open?
  simp only [idx,count,Option.bind_eq_bind,Option.some_bind]
  by_cases h : i ≠ 0 ∨ (g.positive ∧ n=0)
  · rw [if_pos h]; exact .inl rfl
  rw [if_neg h]
  obtain ⟨b,v,memb⟩ := reads (n:=n) (vars:=vars) (s:=s) (xs:=g.spans) (fun k t => kept k (List.mem_append_right _ t))
  rw [v]
  cases b
  · exact .inl rfl
  · have eq : i=0 := by by_cases hi : i=0; exact hi; exact (h (.inl hi)).elim
    exact .inr ⟨n,rfl,congrArg some eq,count,fun pos e => h (.inr ⟨pos,e⟩),kept,memb rfl⟩

end ViveProofs.Renderer.Views.Affine
