-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Static

/-! The body of a static directive begins on a deeper physical
    line and ends before the next line at its column or shallower.
    The final token marks the end of the stream. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical.Static (Region region limit)

/-- The cursor belongs to the body when it is before the end marker
    and either continues a row or opens a deeper row. -/
def Inside (ts : Array Token) (col i : Nat) :=
  i+1 < ts.size ∧ (ts[i-1]!.line = ts[i]!.line ∨ col < ts[i]!.column)

instance : Decidable (Inside ts col i) := by unfold Inside; infer_instance

def Interval (ts : Array Token) (col first stop : Nat) :=
  first ≤ stop ∧ ¬Inside ts col stop ∧ ∀ j, first ≤ j → j < stop → Inside ts col j

theorem Interval.cons (head : Inside ts col start) (tail : Interval ts col (start+1) stop) :
    Interval ts col start stop := by
  refine ⟨Nat.le_trans (Nat.le_succ _) tail.1,tail.2.1,?_⟩
  intro j base lt
  by_cases eq : j = start
  · subst j; exact head
  · exact tail.2.2 j (by omega) lt

theorem Interval.unique (a : Interval ts col start i) (b : Interval ts col start j) : i = j := by
  rcases Nat.lt_trichotomy i j with small | eq | large
  · exact False.elim (a.2.1 (b.2.2 i a.1 small))
  · exact eq
  · exact False.elim (b.2.1 (a.2.2 j b.1 large))

private theorem limit_eq (ts col i) :
    limit ts col i = if Inside ts col i then limit ts col (i+1) else i := by
  rw [limit]
  by_cases live : i+1 < ts.size
  · have here : i < ts.size := by omega
    have prev : i-1 < ts.size := by omega
    simp only [dif_pos live,Inside,getElem!_pos ts i here,getElem!_pos ts (i-1) prev,
      Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,live,true_and]
    by_cases same : ts[i-1].line = ts[i].line
    · simp [same]
    · by_cases deeper : col < ts[i].column <;> simp [same,deeper,Nat.not_le.mpr,←Nat.not_lt]
  · simp [live,Inside]

theorem extent (ts col i) : Interval ts col i (limit ts col i) := by
  rw [limit_eq]
  split
  · rename_i live
    exact Interval.cons live (extent ts col (i+1))
  · rename_i stop
    exact ⟨Nat.le_refl _,stop,by intros; omega⟩
termination_by ts.size - i
decreasing_by have := (show Inside ts col i by assumption).1; omega

def Begins (ts : Array Token) (col first : Nat) :=
  first+1 < ts.size ∧ col < ts[first]!.column ∧ ts[first]!.line ≠ ts[first-1]!.line

def Area (ts : Array Token) (col first : Nat) (body : Region) :=
  Begins ts col first ∧ Interval ts col first body.stop ∧ body.shift = ts[first]!.column-col

theorem region_iff : region path ts anchor first = .ok body ↔ Area ts anchor.column first body := by
  unfold region Area
  by_cases ok : Begins ts anchor.column first
  · have any_ : Inside ts anchor.column first := ⟨ok.1,Or.inr ok.2.1⟩
    have full := Interval.cons any_ (extent ts anchor.column (first+1))
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,Nat.not_le.mpr ok.1,Nat.not_le.mpr ok.2.1,
      ok.2.2,or_false,↓reduceIte,bind,Except.bind,pure,Except.pure,Except.ok.injEq,ok,true_and]
    constructor
    · rintro rfl; exact ⟨full,rfl⟩
    · rintro ⟨size,delta⟩
      cases body
      cases size.unique full
      cases delta
      rfl
  · have err : first+1 ≥ ts.size ∨ ts[first]!.column ≤ anchor.column ∨ ts[first]!.line = ts[first-1]!.line := by
      unfold Begins at ok
      omega
    simp [or_assoc,err,failAt,bind,Except.bind,ok]

theorem Area.bounds (h : Area ts col first body) : first < body.stop ∧ body.stop < ts.size := by
  have positive : Inside ts col first := ⟨h.1.1,Or.inr h.1.2.1⟩
  have lt : first < body.stop := by
    have le := h.2.1.1
    by_cases eq : first = body.stop
    · exact False.elim (h.2.1.2.1 (eq ▸ positive))
    · omega
  have prev := (h.2.1.2.2 (body.stop-1) (by omega) (by omega)).1
  omega

/-- The suffix of a binding includes siblings and can be empty. -/
def Extent (ts : Array Token) (i first : Nat) (body : Region) :=
  if ts[i+1]!.text = "let" then Interval ts (ts[i]!.column-1) first body.stop ∧ body.shift = 0
  else Area ts ts[i]!.column first body

theorem area_iff : Frame.Logical.Static.area path ts i first = .ok body ↔ Extent ts i first body := by
  unfold Frame.Logical.Static.area Extent
  simp only [beq_iff_eq]
  split
  · have full := extent ts (ts[i]!.column-1) first
    constructor
    · intro h; cases h; exact ⟨full,rfl⟩
    · rintro ⟨size,delta⟩
      cases body
      cases size.unique full
      cases delta
      rfl
  · exact region_iff

theorem Extent.bounds (h : Extent ts i first body) :
    first ≤ body.stop ∧ (first < body.stop → body.stop < ts.size) := by
  unfold Extent at h
  split at h
  · refine ⟨h.1.1,fun lt => ?_⟩
    have := (h.1.2.2 (body.stop-1) (by omega) (by omega)).1
    omega
  · obtain ⟨a,b⟩ := h.bounds
    exact ⟨Nat.le_of_lt a,fun _ => b⟩

end ViveProofs.Parser.Layout.Static
