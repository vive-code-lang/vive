-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Join
import Vive.Core.Typing.Join

/-! A source slot merge widens read roots in slot order. Its accepted
    result agrees with the principal weakening for bounded, shaped slots. -/

namespace Vive.Core.Check

open Typing
open Analysis (Domain)

theorem ordered_unique {xs ys : List Nat} (a : xs.Pairwise (· ≤ ·)) (b : ys.Pairwise (· ≤ ·))
    (left : xs.Nodup) (right : ys.Nodup) (same : ∀ i, i ∈ xs ↔ i ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := (same y).mpr List.mem_cons_self; contradiction
  | cons x xs ih =>
    cases ys with
    | nil => have := (same x).mp List.mem_cons_self; contradiction
    | cons y ys =>
      obtain ⟨leastA, ax⟩ := List.pairwise_cons.mp a
      obtain ⟨leastB, bys⟩ := List.pairwise_cons.mp b
      obtain ⟨freshA, dx⟩ := List.nodup_cons.mp left
      obtain ⟨freshB, dy⟩ := List.nodup_cons.mp right
      have xy := List.mem_cons.mp ((same x).mp List.mem_cons_self)
      have yx := List.mem_cons.mp ((same y).mpr List.mem_cons_self)
      have eq : x = y := by
        rcases xy with eq | h
        · exact eq
        rcases yx with eq | k
        · exact eq.symm
        exact Nat.le_antisymm (leastA _ k) (leastB _ h)
      subst y
      congr 1
      apply ih ax bys dx dy
      intro i
      by_cases e : i = x
      · simp [e, freshA, freshB]
      simpa [e] using same i

private def indexed (n : Nat) (ps : List Nat) :=
  ((Std.HashSet.ofList ps).toList.filter (· < n)).mergeSort

private theorem indexed_eq (n : Nat) (ps : List Nat) :
    indexed n ps = (List.range n).filter ps.contains := by
  unfold indexed
  let set := Std.HashSet.ofList ps
  have distinct : set.toList.Nodup := by
    simpa only [List.Nodup, beq_eq_false_iff_ne] using set.distinct_toList
  refine ordered_unique ?_ ((List.pairwise_le_range).filter _) ?_
    (List.filter_sublist.nodup List.nodup_range) ?_
  · simpa using List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by intros; simp_all; omega) (by intros; simp; omega) (set.toList.filter (· < n))
  · exact (List.mergeSort_perm _ _).nodup_iff.mpr (List.filter_sublist.nodup distinct)
  · intro i
    simp [Std.HashSet.mem_toList, Std.HashSet.mem_iff_contains, Std.HashSet.contains_ofList, and_comm]

private theorem joinReads_shape (a b : SlotState) (n : Nat) :
    a.joinReads? b n = if reader a && reader b then
      match (List.range n).filter (a.parents ++ b.parents).contains with
      | [] => none
      | p :: rest => some (.fromOrigins p rest)
    else none := by
  change (if reader a && reader b then
    match indexed n (a.parents ++ b.parents) with
    | [] => none
    | p :: rest => some (SlotState.fromOrigins p rest)
    else none) = _
  rw [indexed_eq]

private theorem joinReads_result (hit : SlotState.joinReads? a b n = some t) :
    reader a ∧ reader b ∧ t = States.collect n (a.parents ++ b.parents) ∧ States.Plain n t := by
  rw [joinReads_shape] at hit
  split at hit <;> try contradiction
  rename_i both
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp both
  split at hit <;> try contradiction
  rename_i p rest eq
  have same : t = States.collect n (a.parents ++ b.parents) := by
    rw [States.collect, eq]
    exact Option.some.inj hit.symm
  subst t
  exact ⟨x, y, rfl, States.plain_collect (i := p) (by rw [States.parents_collect, eq]; exact List.mem_cons_self)⟩

private theorem joinReads_complete (diff : a ≠ b) (ha : States.BoundedRead n a) (hb : States.BoundedRead n b) :
    a.joinReads? b n = some (States.collect n (a.parents ++ b.parents)) := by
  have h : (List.range n).filter (a.parents ++ b.parents).contains ≠ [] := by
    intro eq
    have left : a.parents = [] := by
      cases nil : a.parents <;> try rfl
      rename_i x tail
      have here : x ∈ a.parents := by simp [nil]
      have has : x ∈ (List.range n).filter (a.parents ++ b.parents).contains := by simp [ha.2 x here,here]
      rw [eq] at has; contradiction
    have right : b.parents = [] := by
      cases nil : b.parents <;> try rfl
      rename_i x tail
      have here : x ∈ b.parents := by simp [nil]
      have has : x ∈ (List.range n).filter (a.parents ++ b.parents).contains := by simp [hb.2 x here,here]
      rw [eq] at has; contradiction
    exact diff ((States.lost ha.1 left).trans (States.lost hb.1 right).symm)
  rw [joinReads_shape, ha.1, hb.1]
  unfold States.collect
  cases eq : (List.range n).filter (a.parents ++ b.parents).contains <;> first | rfl | rw [eq] at h; contradiction

theorem unprojected_plain (h : States.Plain n s) : unprojected s := h.bare

/-- The extra unit of rank lets the source checker drop a field
    projection even when called with a malformed parent index. -/
def slotRank (n : Nat) : SlotState → Nat
  | .borrowed _ (some _) => n + 3
  | s => States.rank n s

theorem slotRank_bound (n : Nat) (s : SlotState) : slotRank n s ≤ n+3 := by
  have bound := States.rank_bound n s
  unfold slotRank
  split <;> omega

private theorem ordinary_rank (h : unprojected s) : slotRank n s = States.rank n s := by
  unfold unprojected at h
  split at h <;> first | contradiction | rfl

private theorem canonical_rank (plain : States.Plain n s) : slotRank n s ≤ n+1 := by
  have bound := List.length_filter_le (fun i => !s.parents.contains i) (List.range n)
  rw [ordinary_rank (unprojected_plain plain), States.rank, if_pos plain]
  simp only [List.length_range] at bound
  unfold States.missing
  split <;> omega

private theorem joinReads_rank {slot : Slot} (loan : slot.ty.isLoan) (merged : SlotState.joinReads? a b n = some t) :
    a = t ∨ slotRank n t < slotRank n a := by
  obtain ⟨read, _, eq, plain⟩ := joinReads_result merged
  by_cases old : States.Plain n a
  · have sub : a.parents ⊆ t.parents := by
      rw [eq]
      exact fun i hi => States.mem_collect.mpr ⟨States.plain_bound old hi, List.mem_append_left _ hi⟩
    have le : States.Below slot n a t := .inr (.inr ⟨read, loan, plain, sub⟩)
    rw [ordinary_rank (unprojected_plain plain), ordinary_rank (unprojected_plain old)]
    exact (States.domain slot n).growth le
  have high := canonical_rank plain
  have actual : a ≠ .maybeScalar := by intro eq; cases eq; contradiction
  right
  have large : n+2 ≤ slotRank n a := by
    unfold slotRank
    split
    · omega
    rw [States.rank, if_neg actual, if_neg old]
    omega
  omega

private inductive Source (slot : Slot) (n : Nat) (a b : SlotState) : SlotState → Prop where
  | shared (left : a = .borrowed p field) (right : b.origin? = some p) : Source slot n a b (.borrowed p)
  | union (loan : slot.ty.isLoan) (hit : a.joinReads? b n = some t) : Source slot n a b t
  | forget (can : slot.canForget) : Source slot n a b .maybeScalar

private theorem source_of_join (hit : joinDifferent slots i a b = .ok t) :
    Source slots[i]! slots.size a b t := by
  simp only [joinDifferent, pure_bind] at hit
  repeat' split at hit <;> try contradiction
  all_goals
    cases Except.ok.inj hit
    first | exact .shared rfl (eq_of_beq (by assumption)) | exact .union (by assumption) (by assumption) | exact .forget (by assumption)

private theorem rank_positive (diff : s ≠ .maybeScalar) : 0 < slotRank n s := by
  unfold slotRank
  split
  · omega
  · rw [States.rank, if_neg diff]
    split <;> omega

theorem joinDifferent_rank (hit : joinDifferent slots i a b = .ok t) :
    a = t ∨ slotRank slots.size t < slotRank slots.size a := by
  cases source_of_join hit with
  | @shared p field left _ =>
    subst a
    cases field with
    | none => exact .inl rfl
    | some ix =>
      right
      have bound := States.rank_bound slots.size (.borrowed p)
      change States.rank slots.size (.borrowed p) < slots.size + 3
      omega
  | union loan both => exact joinReads_rank loan both
  | forget =>
    by_cases same : a = .maybeScalar
    · exact .inl same
    right
    change States.rank slots.size .maybeScalar < _
    rw [States.rank, if_pos rfl]
    exact rank_positive same

/-- Shape conditions needed for an accepted production slot merge to
    be a declarative weakening. Forgettable slots carry no loan parents,
    and a field projection lives in a loan slot. -/
def settled : SlotState → Bool
  | .unresolved => false
  | state => state.parents.isEmpty

theorem settled_iff : settled s ↔ s.parents = [] ∧ s ≠ .unresolved := by
  cases s <;> simp [settled,SlotState.parents]

structure Mergeable (slot : Slot) (n : Nat) (s : SlotState) : Prop where
  bound : States.Bounded n s
  quiet : slot.canForget → forgettable slot ∧ settled s
  projected : ∀ p f, s = .borrowed p (some f) → slot.ty.isLoan

theorem Mergeable.forget (h : Mergeable slot n s) (can : slot.canForget) : forgettable slot ∧ s.parents = [] :=
  ⟨(h.quiet can).1,(settled_iff.mp (h.quiet can).2).1⟩

theorem Mergeable.weaken (valid : Mergeable slot n s) (step : States.Below slot n s t) : Mergeable slot n t := by
  rcases step with rfl | ⟨_,rfl,_⟩ | ⟨read,_,plain,_⟩
  · exact valid
  · exact ⟨by intro _ h; contradiction, fun f => ⟨(valid.forget f).1,rfl⟩, by intros; contradiction⟩
  refine ⟨fun _ h => States.plain_bound plain h,?_,?_⟩
  · intro f
    obtain ⟨_,here⟩ := States.reader_parent read (settled_iff.mp (valid.quiet f).2).2
    simp [(valid.forget f).2] at here
  intro p i eq
  have no := unprojected_plain plain
  rw [eq] at no
  contradiction

namespace Join

def choose (slots : Array Slot) (i : Nat) (a b : SlotState) : Result SlotState :=
  if a != b then joinDifferent slots i a b else .ok a

/-- A merged slot can retain only parents already held on an incoming edge. -/
theorem choose_retains (hit : choose slots i a b = .ok v) (hi : parent < slots.size)
    (held : v.retains parent) : a.retains parent ∨ b.retains parent := by
  unfold choose at hit
  split at hit
  · cases source_of_join hit with
    | shared left _ => subst a; exact .inl held
    | union _ got => exact (SlotState.joinReads_retains got hi).mp held
    | forget _ => contradiction
  cases Except.ok.inj hit
  exact .inl held

private theorem forget_possible (h : forgettable s) : s.canForget := by
  unfold forgettable at h
  unfold Slot.canForget
  rcases Bool.or_eq_true_iff.mp h with scalar | extra
  · rcases Bool.or_eq_true_iff.mp scalar with ok | ok
    · simp [ok]
    cases ty : s.ty <;> rw [ty] at ok <;> first | contradiction | exact Bool.or_eq_true_iff.mpr (.inr rfl)
  cases ty : s.ty <;> rw [ty] at extra <;> first | contradiction | exact Bool.or_eq_true_iff.mpr (.inr rfl)

private def shared : SlotState → SlotState → Option Nat
  | .borrowed p _, b => if b.origin? == some p then some p else none
  | _, _ => none

private theorem shared_pair (hit : shared a b = some p) :
    ∃ x y, a = .borrowed p x ∧ b = .borrowed p y := by
  unfold shared at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  cases Option.some.inj hit
  rename_i ok
  unfold SlotState.origin? at ok
  split at ok <;> try contradiction
  cases Option.some.inj (eq_of_beq ok)
  exact ⟨_,_,rfl,rfl⟩

def mergeSlot (slot : Slot) (n : Nat) (a b : SlotState) :=
  if a = b then some a else
    ((shared a b).map (fun p => SlotState.borrowed p)) <|>
      (if slot.ty.isLoan then a.joinReads? b n else none) <|>
      (if slot.canForget then some .maybeScalar else none)

theorem choose_eq : (choose slots i a b).toOption = mergeSlot slots[i]! slots.size a b := by
  unfold choose mergeSlot
  by_cases eq : a = b
  · simp [eq,Except.toOption]
  simp only [eq, if_false, bne_iff_ne, if_pos eq, joinDifferent, inline, pure_bind]
  unfold shared
  generalize a.joinReads? b slots.size = x
  cases a with
  | loan src => cases src <;> cases x <;> simp only <;> repeat' split <;> try rfl
  | _ => cases x <;> simp only <;> repeat' split <;> try rfl

private theorem one_parent (p : Nat) (valid : p < n) :
    States.collect n [p,p] = .borrowed p := by
  have eq : (List.range n).filter ([p,p].contains) = [p] := by
    refine ordered_unique ((List.pairwise_le_range).filter _) (by simp)
      (List.filter_sublist.nodup List.nodup_range) (by simp) ?_
    intro i
    simp
    omega
  rw [States.collect,eq]
  rfl

private theorem mergeSlot_read (loan : slot.ty.isLoan) (diff : a ≠ b)
    (left : States.BoundedRead n a) (right : States.BoundedRead n b) :
    mergeSlot slot n a b = some (States.collect n (a.parents ++ b.parents)) := by
  simp only [mergeSlot, if_neg diff, if_pos loan,joinReads_complete diff left right]
  cases h : shared a b with
  | none => rfl
  | some p =>
    obtain ⟨x,y,rfl,rfl⟩ := shared_pair h
    have valid := left.2 p List.mem_cons_self
    change some (SlotState.borrowed p) = some (States.collect n [p,p])
    rw [one_parent p valid]

private theorem mergeSlot_forget (allow : forgettable slot) (diff : a ≠ b) (empty : a.parents = []) (none_ : b.parents = []) :
    mergeSlot slot n a b = some .maybeScalar := by
  have noParent : shared a b = none := by
    cases h : shared a b with
    | none => rfl
    | some p => obtain ⟨x,y,rfl,_⟩ := shared_pair h; contradiction
  have noRead : a.joinReads? b n = none := by
    cases h : a.joinReads? b n with
    | none => rfl
    | some t =>
      obtain ⟨ra,rb,_⟩ := joinReads_result h
      exact (diff ((States.lost ra empty).trans (States.lost rb none_).symm)).elim
  simp [mergeSlot,diff,noParent,noRead,forget_possible allow]

theorem mergeSlot_least (left : States.Below slot n a u) (right : States.Below slot n b u) :
    ∃ t, mergeSlot slot n a b = some t ∧ States.Below slot n a t ∧
      States.Below slot n b t ∧ States.Below slot n t u := by
  by_cases eq : a = b
  · exact ⟨a,by simp [mergeSlot,eq],.inl rfl,.inl eq.symm,left⟩
  rcases States.upper eq left right with ⟨f,rfl,l,r⟩ | ⟨loan,p⟩
  · exact ⟨_,mergeSlot_forget f eq l r,left,right,.inl rfl⟩
  have ha := (States.read_target p left).1
  have hb := (States.read_target p right).1
  obtain ⟨l,r,best⟩ := States.collect_least eq loan ha hb
  exact ⟨_,mergeSlot_read loan eq ha hb,l,r,best _ left right⟩

theorem mergeSlot_sound (left : Mergeable slot n a) (right : Mergeable slot n b)
    (hit : mergeSlot slot n a b = some t) : States.Below slot n a t ∧ States.Below slot n b t := by
  suffices ∃ u, States.Below slot n a u ∧ States.Below slot n b u by
    obtain ⟨_,l,r⟩ := this
    obtain ⟨_,h,x,y,_⟩ := mergeSlot_least l r
    cases Option.some.inj (hit.symm.trans h)
    exact ⟨x,y⟩
  by_cases eq : a = b
  · exact ⟨b,.inl eq,.inl rfl⟩
  by_cases forget : slot.canForget
  · exact ⟨.maybeScalar,.inr (.inl ⟨(left.forget forget).1,rfl,(left.forget forget).2⟩),
      .inr (.inl ⟨(right.forget forget).1,rfl,(right.forget forget).2⟩)⟩
  have readUnion (loan : slot.ty.isLoan) (x : reader a) (y : reader b) :
      ∃ u, States.Below slot n a u ∧ States.Below slot n b u := by
    obtain ⟨l,r,_⟩ := States.collect_least eq loan ⟨x,left.bound⟩ ⟨y,right.bound⟩
    exact ⟨_,l,r⟩
  cases same : shared a b with
  | some p =>
    obtain ⟨x,y,rfl,rfl⟩ := shared_pair same
    have loan : slot.ty.isLoan := by
      cases x with
      | some f => exact left.projected _ _ rfl
      | none => cases y <;> first | contradiction | exact right.projected _ _ rfl
    exact readUnion loan rfl rfl
  | none =>
    simp [mergeSlot,eq,forget,same] at hit
    obtain ⟨aRead,bRead,_⟩ := joinReads_result hit.2
    exact readUnion hit.1 aRead bRead

/-- The raw order induced by successful source joins. This admits
    exactly the kinds of information loss visible in their results.
    Inputs with declared shapes refine this order to States.Below. -/
def Below (slot : Slot) (n : Nat) (a b : SlotState) : Prop :=
  a = b ∨ (slot.canForget ∧ b = .maybeScalar) ∨
    (∃ p f, a = .borrowed p f ∧ b = .borrowed p) ∨
    (reader a ∧ slot.ty.isLoan ∧ States.Plain n b ∧ ∀ k < n, k ∈ a.parents → k ∈ b.parents)

theorem chosen (hit : choose slots i a b = .ok t) :
    Below slots[i]! slots.size a t ∧ Below slots[i]! slots.size b t := by
  unfold choose at hit
  split at hit
  · cases source_of_join hit with
    | @shared p f l r =>
      have eq : shared a b = some p := by rw [l]; simp [shared,r]
      obtain ⟨x,y,left,right⟩ := shared_pair eq
      exact ⟨.inr (.inr (.inl ⟨_,_,left,rfl⟩)),.inr (.inr (.inl ⟨_,_,right,rfl⟩))⟩
    | union loan merge =>
      obtain ⟨u,v,rfl,plain⟩ := joinReads_result merge
      exact ⟨.inr (.inr (.inr ⟨u,loan,plain,fun _ lt h => States.mem_collect.mpr ⟨lt,List.mem_append_left _ h⟩⟩)),
        .inr (.inr (.inr ⟨v,loan,plain,fun _ lt h => States.mem_collect.mpr ⟨lt,List.mem_append_right _ h⟩⟩))⟩
    | forget can => exact ⟨.inr (.inl ⟨can,rfl⟩),.inr (.inl ⟨can,rfl⟩)⟩
  rename_i same
  cases Except.ok.inj hit
  have eq : a = b := by simpa using same
  exact ⟨.inl rfl,.inl eq.symm⟩

theorem Below.typed (valid : Mergeable slot n a) (h : Below slot n a b) : States.Below slot n a b := by
  rcases h with e | ⟨can,rfl⟩ | ⟨p,f,rfl,rfl⟩ | ⟨read,loan,plain,sub⟩
  · exact .inl e
  · exact .inr (.inl ⟨(valid.forget can).1,rfl,(valid.forget can).2⟩)
  · cases f with
    | none => exact .inl rfl
    | some f =>
      have plain : States.Plain n (.borrowed p) := by
        rw [← one_parent p (valid.bound p List.mem_cons_self)]
        exact States.plain_collect (States.mem_collect.mpr ⟨valid.bound p List.mem_cons_self,List.mem_cons_self⟩)
      exact .inr (.inr ⟨rfl,valid.projected _ _ rfl,plain,fun _ h => h⟩)
  exact .inr (.inr ⟨read,loan,plain,fun k h => sub k (valid.bound k h) h⟩)

theorem new_choice (hit : choose slots i a b = .ok t) : t = a ∨ t = .maybeScalar ∨ reader t := by
  unfold choose at hit
  split at hit
  · cases source_of_join hit with
    | shared => exact .inr (.inr rfl)
    | union _ both => exact .inr (.inr (joinReads_result both).2.2.2.1)
    | forget => exact .inr (.inl rfl)
  exact .inl (Except.ok.inj hit.symm)

end Join
end Vive.Core.Check
