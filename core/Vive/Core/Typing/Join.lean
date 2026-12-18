-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Domain
import Vive.Core.Typing.Frame

/-! A weakening that combines different reads uses slot order for the
    possible parents. Equal inputs retain their exact projection. A strictly
    weaker state has fewer remaining refinements, even in a cyclic graph. -/
namespace Vive.Core.Typing

open Analysis

namespace States

theorem state_spec (xs : List Nat) :
    unprojected (WindowOrigins.state xs) ∧ (WindowOrigins.state xs).parents = xs := by
  cases xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons i rest => cases rest <;> exact ⟨rfl,rfl⟩

def collect (n : Nat) (ps : List Nat) := WindowOrigins.state ((List.range n).filter ps.contains)

theorem parents_collect : (collect n ps).parents = (List.range n).filter ps.contains := (state_spec _).2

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

theorem parents (h : Widening target slot a b) : a.parents ⊆ b.parents := by
  rcases h with rfl | ⟨_,_,nil⟩ | ⟨_,_,_,sub⟩
  · simp
  · simp [nil]
  · exact sub

theorem empty (h : Widening target slot a b) (none_ : b.parents = []) : a.parents = [] := by
  cases eq : a.parents <;> try rfl
  have bad := parents h (eq ▸ List.mem_cons_self)
  rw [none_] at bad; contradiction

def terminal (a : SlotState) := a.parents = [] ∧ a ≠ .unresolved

theorem terminal_widens (h : Weakens slot a b) (t : terminal a) : terminal b := by
  rcases h with rfl | ⟨_,rfl,_⟩ | ⟨r,_,_,_⟩
  · exact t
  · exact ⟨rfl,by intro h; contradiction⟩
  exact (t.2 (lost r t.1)).elim

theorem compose (h : Widening target slot a b) (k : Widening target slot b c) : Widening target slot a c := by
  rcases k with rfl | ⟨f,eq,no⟩ | ⟨r,t,p,sub⟩
  · exact h
  · exact .inr (.inl ⟨f,eq,empty h no⟩)
  rcases h with rfl | ⟨_,rfl,_⟩ | ⟨s,_,_,sub'⟩
  · exact .inr (.inr ⟨r,t,p,sub⟩)
  · contradiction
  exact .inr (.inr ⟨s,t,p,fun _ hi => sub (sub' hi)⟩)

def Plain (n : Nat) (s : SlotState) : Prop :=
  reader s ∧ s = collect n s.parents

private instance : Decidable (Plain n s) := by unfold Plain; infer_instance

theorem collected_plain (n : Nat) (ps : List Nat) : Plain n (collect n ps) :=
  ⟨unprojected_reader (state_spec _).1,collect_eq fun _ lt => by simp [mem_collect,lt]⟩

theorem Plain.bare (p : Plain n b) : unprojected b := by
  rw [p.2]
  exact (state_spec _).1

theorem plain_bound (p : Plain n s) (h : i ∈ s.parents) : i < n := by
  rw [p.2] at h
  exact (mem_collect.mp h).1

/-- The principal order refines the explicit rule by choosing one
    representation for a widened parent set. -/
abbrev Below (slot : Slot) (n : Nat) := Widening (Plain n) slot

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
    exact .inr (.inr ⟨(collected_plain n b.parents).1,loan,read,
      fun _ hit => (mem_collect.mp hit).2⟩)
  · exact .inl rfl

/-- In slot order, inclusion of parent sets is a subsequence relation. -/
private theorem subparents (a : Plain n u) (b : Plain n v) (sub : u.parents ⊆ v.parents) :
    u.parents.Sublist v.parents := by
  have both (i) : (u.parents.contains i && v.parents.contains i) = u.parents.contains i := by
    by_cases mem : i ∈ u.parents
    · simp [mem,sub mem]
    simp [mem]
  have h := List.filter_sublist (p:=u.parents.contains) (l:=(List.range n).filter v.parents.contains)
  simp only [List.filter_filter,both] at h
  rwa [←parents_collect,←parents_collect,←a.2,←b.2] at h

def rank (n : Nat) (s : SlotState) : Nat :=
  if s = .maybeScalar then 0 else if Plain n s then 1 + (n - s.parents.length) else n + 2

theorem rank_bound (n : Nat) (a : SlotState) : rank n a ≤ n + 2 := by
  unfold rank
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
  · have seq := subparents old p sub
    by_cases same : b.parents.length ≤ a.parents.length
    · exact .inl (old.2.trans ((congrArg (collect n) (seq.eq_of_length_le same)).trans p.2.symm))
    have bound : b.parents.length ≤ n := by
      rw [p.2,parents_collect]
      simpa using List.length_filter_le b.parents.contains (List.range n)
    right; simp only [rank,if_neg ra,if_neg rb,if_pos old,if_pos p]; omega
  right; simp only [rank,if_neg ra,if_neg rb,if_neg old,if_pos p]; omega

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
  ⟨Below slot n,fun _ => .inl rfl,compose,rank n,growth,fun a b =>
    if eq : a == b then .ok a (.inl rfl) (.inl (eq_of_beq eq).symm) (fun _ h _ => h)
    else mergeDifferent slot n a b (by simpa using eq)⟩

theorem bound (slot : Slot) (n : Nat) (s : SlotState) : (domain slot n).rank s ≤ n + 2 := rank_bound n s

end States
end Vive.Core.Typing
