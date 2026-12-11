-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Domain
import Vive.Core.Typing.Frame

/-! A weakening that combines different reads uses slot order for the
    possible parents. Equal inputs retain their exact projection. A strictly
    weaker state has fewer remaining refinements, even in a cyclic graph. -/
namespace Vive.Core.Typing

open Analysis

namespace States

def collect (n : Nat) (ps : List Nat) : SlotState :=
  match (List.range n).filter ps.contains with
  | [] => .unresolved
  | p :: rest => .fromOrigins p rest

theorem parents_collect :
    (collect n ps).parents = (List.range n).filter ps.contains := by
  unfold collect
  generalize (List.range n).filter ps.contains = xs
  cases xs with
  | nil => rfl
  | cons x rest => cases rest <;> rfl

theorem mem_collect : i ∈ (collect n ps).parents ↔ i < n ∧ i ∈ ps := by
  simp [parents_collect]

theorem collect_eq (agree : ∀ i < n, i ∈ ps ↔ i ∈ qs) :
    collect n ps = collect n qs := by
  have eq : (List.range n).filter ps.contains = (List.range n).filter qs.contains :=
    List.filter_congr fun i hi => by simpa using agree i (List.mem_range.mp hi)
  unfold collect
  rw [eq]

theorem reader_parent (h : reader s) (known : s ≠ .unresolved) : ∃ i, i ∈ s.parents := by
  cases s with
  | child k _ => exact ⟨k,by simp [SlotState.parents]⟩
  | loan o => cases o <;> simp [SlotState.parents,LoanOrigin.roots]
  | _ => contradiction

theorem lost (h : reader s) (nil : s.parents = []) : s = .unresolved := by
  apply Decidable.byContradiction
  intro bad
  obtain ⟨_,m⟩ := reader_parent h bad
  rw [nil] at m; contradiction

theorem unprojected_reader (h : unprojected s) : reader s := by
  unfold unprojected at h
  split at h <;> first | rfl | contradiction

theorem parents (h : Weakens slot a b) : a.parents ⊆ b.parents := by
  rcases h with rfl | ⟨_,_,nil⟩ | ⟨_,_,_,sub⟩
  · simp
  · simp [nil]
  · exact sub

theorem empty (h : Weakens slot a b) (none_ : b.parents = []) : a.parents = [] := by
  cases eq : a.parents <;> try rfl
  have bad := parents h (eq ▸ List.mem_cons_self)
  rw [none_] at bad; contradiction

def terminal (a : SlotState) := a.parents = [] ∧ a ≠ .unresolved

theorem terminal_widens (h : Weakens slot a b) (t : terminal a) : terminal b := by
  rcases h with rfl | ⟨_,rfl,_⟩ | ⟨r,_,_,_⟩
  · exact t
  · exact ⟨rfl,by intro h; contradiction⟩
  exact (t.2 (lost r t.1)).elim

theorem compose (h : Weakens slot a b) (k : Weakens slot b c) : Weakens slot a c := by
  rcases k with rfl | ⟨f,eq,no⟩ | ⟨r,t,p,sub⟩
  · exact h
  · exact .inr (.inl ⟨f,eq,empty h no⟩)
  rcases h with rfl | ⟨_,rfl,_⟩ | ⟨s,_,_,sub'⟩
  · exact .inr (.inr ⟨r,t,p,sub⟩)
  · contradiction
  exact .inr (.inr ⟨s,t,p,fun _ hi => sub (sub' hi)⟩)

theorem reader_collect (n : Nat) (ps : List Nat) : reader (collect n ps) := by
  unfold collect
  generalize (List.range n).filter ps.contains = xs
  cases xs <;> try rfl
  rename_i i rest
  cases rest <;> rfl

def Plain (n : Nat) (s : SlotState) : Prop :=
  reader s ∧ s = collect n s.parents

private instance : Decidable (Plain n s) := by unfold Plain; infer_instance

theorem collected_plain (n : Nat) (ps : List Nat) : Plain n (collect n ps) :=
  ⟨reader_collect n ps,collect_eq fun _ lt => by simp [mem_collect,lt]⟩

theorem plain_collect (_h : i ∈ (collect n ps).parents) : Plain n (collect n ps) := collected_plain _ _

theorem Plain.bare (p : Plain n b) : unprojected b := by
  rw [p.2]
  unfold collect
  generalize (List.range n).filter b.parents.contains = xs
  cases xs <;> try rfl
  rename_i i rest
  cases rest <;> rfl

theorem plain_bound (p : Plain n s) (h : i ∈ s.parents) : i < n := by
  rw [p.2] at h
  exact (mem_collect.mp h).1

/-- The principal order refines the explicit rule by choosing one
    representation for a widened parent set. -/
def Below (slot : Slot) (n : Nat) (a b : SlotState) : Prop :=
  a = b ∨ (forgettable slot ∧ b = .maybeScalar ∧ a.parents = []) ∨
    (reader a ∧ slot.ty.isLoan ∧ Plain n b ∧ a.parents ⊆ b.parents)

theorem weakens (h : Below slot n a b) : Weakens slot a b := by
  rcases h with eq | forget | ⟨read,t,p,sub⟩
  · exact .inl eq
  · exact .inr (.inl forget)
  exact .inr (.inr ⟨read,t,p.bare,sub⟩)

/-- Represent an unordered set of read parents in slot order. This
    normalization is confined to the comparison with arbitrary solutions. -/
def normalize (slot : Slot) (n : Nat) (b : SlotState) : SlotState :=
  if slot.ty.isLoan && unprojected b then collect n b.parents else b

def Bounded (n : Nat) (b : SlotState) := ∀ i ∈ b.parents, i < n

theorem to_normal (h : Weakens slot a b) (valid : Bounded n b) : Below slot n a (normalize slot n b) := by
  unfold normalize
  split
  · rename_i both
    obtain ⟨loan,read⟩ := Bool.and_eq_true_iff.mp both
    have target := collected_plain n b.parents
    have r : reader a := by
      rcases h with rfl | ⟨_,rfl,_⟩ | ⟨r,_⟩
      · exact unprojected_reader read
      · contradiction
      · exact r
    exact .inr (.inr ⟨r,loan,target,fun _ hit =>
      mem_collect.mpr ⟨valid _ (parents h hit),parents h hit⟩⟩)
  · rename_i no
    rcases h with eq | f | ⟨_,r,p,_⟩
    · exact .inl eq
    · exact .inr (.inl f)
    simp [r,p] at no

theorem from_normal (_valid : Bounded n b) : Weakens slot (normalize slot n b) b := by
  unfold normalize
  split
  · rename_i both
    obtain ⟨loan,read⟩ := Bool.and_eq_true_iff.mp both
    exact .inr (.inr ⟨reader_collect n b.parents,loan,read,
      fun _ hit => (mem_collect.mp hit).2⟩)
  · exact .inl rfl

private theorem trans (h : Below slot n a b) (k : Below slot n b c) : Below slot n a c := by
  rcases k with rfl | ⟨f,e,no⟩ | ⟨r,t,p,sub⟩
  · exact h
  · exact .inr (.inl ⟨f,e,empty (weakens h) no⟩)
  rcases h with rfl | ⟨_,rfl,_⟩ | ⟨s,_,_,sub'⟩
  · exact .inr (.inr ⟨r,t,p,sub⟩)
  · contradiction
  exact .inr (.inr ⟨s,t,p,fun _ hi => sub (sub' hi)⟩)

def missing (xs ps : List Nat) : Nat :=
  (xs.filter fun i => !ps.contains i).length

theorem missing_growth (xs : List Nat) (h : ps ⊆ qs) :
    (∀ i ∈ xs, i ∈ ps ↔ i ∈ qs) ∨ missing xs qs < missing xs ps := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.forall_mem_cons] at *
    have agree : (∀ i ∈ xs, i ∈ ps ↔ i ∈ qs) → missing xs ps = missing xs qs := by
      intro h
      unfold missing
      congr 1
      exact List.filter_congr fun j hj => by simpa using h j hj
    have incl : i ∈ ps → i ∈ qs := fun hit => h hit
    have le : missing xs qs ≤ missing xs ps :=
      ih.elim (fun ok => by simp [agree ok]) Nat.le_of_lt
    by_cases a : i ∈ ps <;> by_cases b : i ∈ qs <;> simp_all [missing]; omega

def rank (n : Nat) (s : SlotState) : Nat :=
  if s = .maybeScalar then 0 else if Plain n s then 1 + missing (List.range n) s.parents else n + 2

theorem rank_bound (n : Nat) (a : SlotState) : rank n a ≤ n + 2 := by
  have le := List.length_filter_le (fun i => !a.parents.contains i) (List.range n)
  unfold rank missing
  simp only [List.length_range] at le
  split <;> (try split) <;> omega

private theorem growth (h : Below slot n a b) : a = b ∨ rank n b < rank n a := by
  rcases h with eq | ⟨_,rfl,_⟩ | ⟨r,_,p,sub⟩
  · exact .inl eq
  · by_cases eq : a = .maybeScalar
    · exact .inl eq
    right
    simp [rank,eq]
    split <;> omega
  have ra : a ≠ .maybeScalar := by rintro rfl; contradiction
  have rb : b ≠ .maybeScalar := by rintro rfl; have := p.1; contradiction
  by_cases old : Plain n a
  · rcases missing_growth (List.range n) sub with agree | lt
    · exact .inl (old.2.trans ((collect_eq fun i hi => agree i (List.mem_range.mpr hi)).trans p.2.symm))
    · right; simpa [rank,ra,rb,p,old] using lt
  right
  have le := List.length_filter_le (fun i => !b.parents.contains i) (List.range n)
  simp [rank,ra,rb,p,old,missing,List.length_range] at *
  omega

def BoundedRead (n : Nat) (a : SlotState) : Prop :=
  reader a ∧ ∀ i ∈ a.parents, i < n

private instance : Decidable (BoundedRead n a) := by unfold BoundedRead; infer_instance

theorem read_target (p : Plain n b) (h : Below slot n a b) :
    BoundedRead n a ∧ a.parents ⊆ b.parents := by
  rcases h with rfl | ⟨_,rfl,_⟩ | ⟨read,_,_,sub⟩
  · exact ⟨⟨p.1,fun _ hi => plain_bound p hi⟩,fun _ hi => hi⟩
  · have := p.1; contradiction
  exact ⟨⟨read,fun _ hi => plain_bound p (sub hi)⟩,sub⟩

theorem upper (diff : a ≠ b) (left : Below slot n a u) (right : Below slot n b u) :
    (forgettable slot ∧ u = .maybeScalar ∧ a.parents = [] ∧ b.parents = []) ∨ (slot.ty.isLoan ∧ Plain n u) := by
  have both (e : u = .maybeScalar) : a.parents = [] ∧ b.parents = [] :=
    ⟨empty (weakens left) (by rw [e]; rfl),empty (weakens right) (by rw [e]; rfl)⟩
  rcases left with eq | ⟨f,k,_⟩ | ⟨_,loan,p,_⟩
  · rcases right with eq' | ⟨f,k,_⟩ | ⟨_,loan,p,_⟩
    · exact (diff (eq.trans eq'.symm)).elim
    · exact .inl ⟨f,k,both k⟩
    · exact .inr ⟨loan,p⟩
  · exact .inl ⟨f,k,both k⟩
  · exact .inr ⟨loan,p⟩

theorem collect_least (eq : a ≠ b) (loan : slot.ty.isLoan) (ha : BoundedRead n a) (hb : BoundedRead n b) :
    let both := collect n (a.parents ++ b.parents)
    Below slot n a both ∧ Below slot n b both ∧
      ∀ u, Below slot n a u → Below slot n b u → Below slot n both u := by
  let both := collect n (a.parents ++ b.parents)
  have left : a.parents ⊆ both.parents := fun _ hi =>
    mem_collect.mpr ⟨ha.2 _ hi,List.mem_append_left _ hi⟩
  have right : b.parents ⊆ both.parents := fun _ hi =>
    mem_collect.mpr ⟨hb.2 _ hi,List.mem_append_right _ hi⟩
  have p : Plain n both := collected_plain _ _
  exact ⟨.inr (.inr ⟨ha.1,loan,p,left⟩),.inr (.inr ⟨hb.1,loan,p,right⟩),by
    intro u l r
    rcases upper eq l r with ⟨_,_,ba,bb⟩ | ⟨loan,q⟩
    · exact (eq ((lost ha.1 ba).trans (lost hb.1 bb).symm)).elim
    refine .inr (.inr ⟨p.1,loan,q,fun _ hi => ?_⟩)
    exact (List.mem_append.mp (mem_collect.mp hi).2).elim
      (fun hit => (read_target q l).2 hit) (fun hit => (read_target q r).2 hit)⟩

private def mergeDifferent (slot : Slot) (n : Nat) (a b : SlotState) (eq : a ≠ b) :
    Merge (Below slot n) a b :=
  if reads : (BoundedRead n a ∧ BoundedRead n b) ∧ slot.ty.isLoan then
    let rule := collect_least eq reads.2 reads.1.1 reads.1.2
    .ok (collect n (a.parents ++ b.parents)) rule.1 rule.2.1 rule.2.2
  else
    have onlyForget : ∀ u, Below slot n a u → Below slot n b u →
        u = .maybeScalar ∧ forgettable slot ∧ a.parents = [] ∧ b.parents = [] := by
      intro u l r
      obtain ⟨f,k,rest⟩ := (upper eq l r).resolve_right fun ⟨ty,p⟩ =>
        reads ⟨⟨(read_target p l).1,(read_target p r).1⟩,ty⟩
      exact ⟨k,f,rest⟩
    if f : forgettable slot ∧ a.parents = [] ∧ b.parents = [] then
      .ok .maybeScalar (.inr (.inl ⟨f.1,rfl,f.2.1⟩)) (.inr (.inl ⟨f.1,rfl,f.2.2⟩))
        (fun u l r => .inl (onlyForget u l r).1.symm)
    else .conflict fun u l r => f (onlyForget u l r).2

/-- Look up a declaration only when the arriving states differ. -/
@[macro_inline] def domain (slot : Slot) (n : Nat) : Domain SlotState :=
  ⟨Below slot n,fun _ => .inl rfl,trans,rank n,growth,fun a b =>
    if eq : a == b then .ok a (.inl rfl) (.inl (eq_of_beq eq).symm) (fun _ h _ => h)
    else mergeDifferent slot n a b (by simpa using eq)⟩

theorem bound (slot : Slot) (n : Nat) (s : SlotState) : (domain slot n).rank s ≤ n + 2 := rank_bound n s

end States
end Vive.Core.Typing
