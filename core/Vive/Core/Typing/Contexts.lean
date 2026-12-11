-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Join
import Vive.Core.Typing.Rules

namespace Vive.Core.Typing

open Analysis

namespace Context

@[inline] def slots (g : Env) (i : Nat) := States.domain (g.slot i) g.slots.size

def Below (g : Env) (a b : Point) : Prop :=
  (Domain.arrays (slots g)).le a.frame b.frame ∧ (b.vacancy = none ∨ a.vacancy = b.vacancy)

theorem width (h : Below g a b) : a.frame.size = b.frame.size :=
  ((Domain.arrays_iff _).mp h.1).1

theorem fits (h : Below g a b) (valid : b.frame.size = g.slots.size) :
    Fits g a.frame b.frame ∧ (b.vacancy = none ∨ b.vacancy = a.vacancy) := by
  refine ⟨⟨(width h).trans valid,valid,?_⟩,h.2.imp_right Eq.symm⟩
  intro i hi
  have ha : i < a.frame.size := by simpa [width h,valid] using hi
  have hb : i < b.frame.size := by simpa [valid] using hi
  rw [getElem?_pos a.frame i ha,getElem?_pos b.frame i hb]
  exact States.weakens (((Domain.arrays_iff _).mp h.1).2 i _ _ (getElem?_pos a.frame i ha) (getElem?_pos b.frame i hb))

private theorem trans (h : Below g a b) (k : Below g b c) : Below g a c := by
  refine ⟨(Domain.arrays _).trans h.1 k.1,?_⟩
  rcases k.2 with empty | eq
  · exact .inl empty
  rw [← eq]
  exact h.2

private def rank (g : Env) (s : Point) :=
  (Domain.arrays (slots g)).rank s.frame + s.vacancy.toList.length

private theorem growth (h : Below g a b) : a = b ∨ rank g b < rank g a := by
  cases a; cases b
  rename_i f x k y
  have cell := (Domain.arrays _).growth h.1
  have fact := h.2
  dsimp only at cell fact
  rcases cell with rfl | smaller <;> cases x <;> cases y <;> simp_all [rank]; omega

private def merge (g : Env) (a b : Point) : Merge (Below g) a b :=
  match (Domain.arrays (slots g)).merge a.frame b.frame with
  | .conflict e => .conflict fun _ x y => e _ x.1 y.1
  | .ok frame l r best =>
    .ok ⟨frame,VacantSuffix.common a.vacancy b.vacancy⟩
      ⟨l,by unfold VacantSuffix.common; split <;> simp_all⟩
      ⟨r,by unfold VacantSuffix.common; split <;> simp_all⟩
      (fun _ x y => ⟨best _ x.1 y.1,by
        rcases x.2 with empty | eq
        · exact .inl empty
        rcases y.2 with empty | eq'
        · exact .inl empty
        simp [VacantSuffix.common,eq,eq']⟩)

def domain (g : Env) : Domain Point :=
  ⟨Below g,fun _ => ⟨(Domain.arrays _).refl _,.inr rfl⟩,trans,rank g,growth,merge g⟩

private def At (g : Env) : Option Point → Option Point → Prop
  | none, none => True
  | none, some t => t.frame.size = g.slots.size
  | some s, some t => Below g s t
  | some _, none => False

private def height (g : Env) : Option Point → Nat
  | none => g.slots.size * (g.slots.size + 2) + 2
  | some s => rank g s

private theorem first (h : At g none (some s)) : height g (some s) < height g none := by
  have le := Domain.weight_bound (slots g) (fun i x => States.bound (g.slot i) g.slots.size x) 0 s.frame.toList
  change s.frame.size = g.slots.size at h
  simp only [Array.length_toList,h] at le
  simp only [height,rank,Domain.arrays]
  cases s.vacancy <;> simp <;> omega

private def mergeAt (g : Env) : (x y : Option Point) → Merge (At g) x y
  | none, none => .ok none trivial trivial (fun _ h _ => h)
  | none, some s =>
    if w : s.frame.size = g.slots.size then .ok (some s) w ((domain g).refl s) (fun _ _ h => h)
    else .conflict (by intro u l r; cases u; contradiction; exact w ((width r).trans l))
  | some s, none =>
    if w : s.frame.size = g.slots.size then .ok (some s) ((domain g).refl s) w (fun _ h _ => h)
    else .conflict (by intro u l r; cases u; contradiction; exact w ((width l).trans r))
  | some s, some t =>
    if same : s = t then .ok (some s) ((domain g).refl s) (same ▸ (domain g).refl s) (fun _ h _ => h)
    else match merge g s t with
    | .conflict e => .conflict (by intro u l r; cases u; contradiction; exact e _ l r)
    | .ok c l r best => .ok (some c) l r (by intro u a b; cases u; contradiction; exact best _ a b)

def optional (g : Env) : Domain (Option Point) where
  le := At g
  refl x := by cases x; trivial; exact (domain g).refl _
  trans h k := by
    rename_i a b c
    cases a <;> cases b <;> cases c <;> try contradiction
    all_goals first | assumption | exact (width k).symm.trans h | exact trans h k
  rank := height g
  growth h := by
    rename_i a b
    cases a <;> cases b
    · exact .inl rfl
    · exact .inr (first h)
    · contradiction
    · exact (growth h).imp_left (congrArg some)
  merge := mergeAt g

end Context
end Vive.Core.Typing
