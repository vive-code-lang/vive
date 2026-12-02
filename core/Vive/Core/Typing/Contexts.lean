-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Join

namespace Vive.Core.Typing
namespace Domain

variable {α : Type} (d : Nat → Domain α)

def Cells : Nat → List α → List α → Prop
  | _, [], [] => True
  | i, a :: as, b :: bs => (d i).le a b ∧ Cells (i+1) as bs
  | _, _, _ => False

private theorem cells_refl : ∀ i as, Cells d i as as
  | _, [] => True.intro
  | i, a :: as => ⟨(d i).refl a,cells_refl (i+1) as⟩

private theorem cells_trans (h : Cells d i as bs) (k : Cells d i bs cs) : Cells d i as cs := by
  induction as generalizing i bs cs <;> cases bs <;> cases cs <;> try contradiction
  · trivial
  · rename_i a as ih b bs c cs
    exact ⟨(d i).trans h.1 k.1,ih h.2 k.2⟩

def weight : Nat → List α → Nat
  | _, [] => 0
  | i, a :: as => (d i).rank a + weight (i+1) as

private theorem grows (h : Cells d i as bs) : as = bs ∨ weight d i bs < weight d i as := by
  induction as generalizing i bs <;> cases bs <;> try contradiction
  · exact .inl rfl
  · rename_i a as ih b bs
    rcases (d i).growth h.1 with rfl | one <;> rcases ih h.2 with rfl | many
    · exact .inl rfl
    all_goals right; simp only [weight]; omega

private def mergeCells (i : Nat) : (as bs : List α) → Merge (Cells d i) as bs
  | [], [] => .ok [] trivial trivial (fun _ h _ => h)
  | [], _ :: _ | _ :: _, [] => .conflict (by intro us l r; cases us <;> contradiction)
  | a :: as, b :: bs =>
    match (d i).merge a b with
    | .conflict e => .conflict (by intro us l r; cases us; contradiction; exact e _ l.1 r.1)
    | .ok c l r best =>
      match mergeCells (i+1) as bs with
      | .conflict e => .conflict (by intro us x y; cases us; contradiction; exact e _ x.2 y.2)
      | .ok cs ls rs all =>
        .ok (c :: cs) ⟨l,ls⟩ ⟨r,rs⟩ (by
          intro us x y
          cases us; contradiction
          exact ⟨best _ x.1 y.1,all _ x.2 y.2⟩)

def arrays : Domain (Array α) where
  le a b := Cells d 0 a.toList b.toList
  refl _ := cells_refl ..
  trans := cells_trans d
  rank a := weight d 0 a.toList
  growth h := (grows d h).imp_left Array.toList_inj.mp
  merge a b := match mergeCells d 0 a.toList b.toList with
    | .conflict e => .conflict fun u => e u.toList
    | .ok c l r best => .ok c.toArray l r fun u => best u.toList

private theorem cells_iff : Cells d i as bs ↔ as.length = bs.length ∧
    ∀ j x y, as[j]? = some x → bs[j]? = some y → (d (i+j)).le x y := by
  induction as generalizing i bs <;> cases bs <;> try simp [Cells]
  rename_i a as ih b bs
  rw [ih]
  constructor
  · rintro ⟨one,len,rest⟩
    refine ⟨len,?_⟩
    rintro (_|j) x y hx hy
    · simpa [← Option.some.inj hx,← Option.some.inj hy] using one
    · simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using rest j x y hx hy
  · rintro ⟨len,atIndex⟩
    refine ⟨atIndex 0 a b rfl rfl,len,?_⟩
    intro j x y hx hy
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using atIndex (j+1) x y hx hy

theorem arrays_iff : (arrays d).le a b ↔ a.size = b.size ∧
    ∀ i x y, a[i]? = some x → b[i]? = some y → (d i).le x y := by
  simp only [arrays,cells_iff,Array.length_toList,Array.getElem?_toList,Nat.zero_add]

theorem weight_bound (hb : ∀ i x, (d i).rank x ≤ n) (i : Nat) (xs : List α) :
    weight d i xs ≤ xs.length * n := by
  induction xs generalizing i
  · simp [weight]
  · rename_i x xs ih
    simpa [weight,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (hb i x) (ih (i+1))

end Domain
namespace Context

def slots (g : Env) (i : Nat) := States.domain (g.slot i) g.slots.size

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
