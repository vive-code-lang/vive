-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapDisjoint.Shape

/-! Equal counts plus inclusion of all hits is exact agreement of the
    two sets of occupied indices, even at different capacities. -/
namespace Vive.Core.Reference.Library.MapDisjoint.Batch

private def live (xs : List (Option α)) (i : Nat) := xs[i]?.join.isSome
private def count (xs : List (Option α)) := (xs.filterMap id).length
private theorem zero (xs : List (Option α)) : count xs=0 ↔ ∀ i, live xs i=false := by
  induction xs with
  | nil => simp [live,count]
  | cons x xs ih =>
    cases x
    · change count xs=0 ↔ _
      rw [ih]
      exact ⟨fun h i => by cases i; rfl; exact h _,fun h i => h (i+1)⟩
    · constructor
      · simp [count]
      · intro h;have := h 0;contradiction

private theorem subset (xs : List (Option α)) (ys : List (Option β))
    (want : ∀ i, live xs i → live ys i) :
    count xs≤count ys ∧ (count xs=count ys ↔ ∀ i, live xs i=live ys i) := by
  induction xs generalizing ys with
  | nil =>
    refine ⟨Nat.zero_le _,?_⟩
    change 0=count ys ↔ _
    rw [eq_comm,zero]
    exact ⟨fun h i => by rw [h];simp [live],fun h i => by rw [←h];simp [live]⟩
  | cons x xs ih =>
    cases ys with
    | nil =>
      have none_ (i) : live (x::xs) i=false := by
        cases e:live (x::xs) i
        · rfl
        · have := want i e;simp [live] at this
      rw [(zero _).mpr none_]
      exact ⟨Nat.zero_le _,fun _ i => by rw [none_];simp [live],fun _ => rfl⟩
    | cons y ys =>
      obtain ⟨le,eq⟩ := ih ys (fun i => want (i+1))
      have same : (∀ i, live (x::xs) i=live (y::ys) i) ↔ x.isSome=y.isSome ∧ count xs=count ys :=
        ⟨fun h => ⟨h 0,eq.mpr (fun i => h (i+1))⟩,
         fun h i => by cases i;exact h.1;exact eq.mp h.2 _⟩
      rw [same]
      have start := want 0
      cases x <;> cases y <;> simp [live,count] at start ⊢ <;> unfold count at le <;> omega

theorem exact_positions (x : Batch) :
    x.aligned=true ↔ ∀ i, (x.ticket i).isSome=(x.replacement i).isSome := by
  rw [aligned_iff]
  have identity (h : ∀ i, (x.ticket i).isSome → (x.replacement i).isSome) :
      Sparse.Occupancy.total x.keys=Sparse.Occupancy.total x.values ↔
        ∀ i, (x.ticket i).isSome=(x.replacement i).isSome := by
    have sub : ∀ i, live x.keys.toList i → live x.values.toList i := by simpa [live,ticket,replacement] using h
    simpa [live,count,ticket,replacement,Sparse.Occupancy.total] using (subset _ _ sub).2
  constructor
  · rintro ⟨n,has⟩
    apply (identity ?_).mp n
    intro i hit
    obtain ⟨t,a⟩ := Option.isSome_iff_exists.mp hit
    simpa [available,hit] using has i (bound a)
  · intro h
    exact ⟨(identity (fun i a => (h i) ▸ a)).mpr h,fun i _ => by simp [available,h i]⟩

/-- The handle records no property of the editable values. Replacing
    the entire storage changes only the position check and its release. -/
theorem Valid.replace {x : Batch} (ok : x.Valid) (ys : Array (Option Value)) (fit : ys.size<UInt64.size) :
    {x with values:=ys}.Valid := ⟨ok.keysFit,fit,ok.vacancy,ok.distinct⟩

end Vive.Core.Reference.Library.MapDisjoint.Batch
