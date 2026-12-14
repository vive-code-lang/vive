-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Route

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open Linear (Kind role registers outside)
open FrameOccupancy.Composition (Matches)

variable {s : Slots}

private theorem Ledger.detached (h : Ledger tags m (plus (count d s) other)) (empty : s[i]! = none) :
    Detached d s i := by
  intro j member src
  by_cases eq : i = j
  · subst j; exact empty
  have closed := h.closedOver (xs := [i]) (by simpa using empty)
  by_cases missing : s[j]! = none
  · exact missing
  exact (closed j (by simp [outside,member,Ne.symm eq]) missing _ src (by simp)).elim

private theorem Ledger.issueView (h : Ledger tags m f) (lookup : cells tags m pool = some xs)
    (change_ : Adds f g (.view pool)) : Ledger tags m g := by
  refine ⟨(change_.other (by simp)).trans h.valid,?_,?_,?_⟩
  · intro p; rw [change_.other (by simp),h.owners]
  · intro p hit
    by_cases same : p = pool
    · simp [same,lookup]
    rw [change_.other (by simp [same])] at hit
    exact h.views _ hit
  · intro p i; rw [change_.other (by simp),h.tickets]

theorem Ledger.borrow (h : Ledger tags m (plus (count d s) other))
    (seen : Matches rs args row s) (width : s.size = d.slots.length)
    (rule : Borrow d row dst src path) (ran : runOp policy s m (.borrow dst src path) = .ok out) :
    Ledger tags out.mem (plus (count d out.slots) other) ∧ Local (count d s) (count d out.slots) := by
  obtain ⟨v,read,done⟩ := Result.bind_ok ran
  cases done
  by_cases hit : dst ∈ registers d
  rotate_left
  · rw [skip hit]; exact ⟨h,.same⟩
  obtain ⟨kind,empty,fields,source,observed,same⟩ := rule hit
  have room : dst < s.size := by rw [width]; exact List.mem_range.mp (List.mem_filter.mp hit).1
  have live := present seen observed
  obtain ⟨_,base,more⟩ := Result.bind_ok read
  obtain ⟨_,value,resolve⟩ := Result.bind_ok base
  rw [fields] at more
  cases more
  have named : ∃ id xs, Opened tags (itemType d src) m id xs ∧ v = .opaque "destinations" id ∧
      Supports (count d s) ⟨id,itemType d src⟩ := by
    cases indirect : path.indirect <;> simp only [indirect,Bool.false_eq_true,↓reduceIte] at source resolve
    · obtain ⟨id,xs,found,held⟩ := h.owner source live
      rw [held] at value; cases value; cases resolve
      exact ⟨id,xs,found,rfl,.inl (credit_exists source.1 (owner_credit source held))⟩
    · obtain ⟨id,xs,found,held⟩ := h.view source live
      rw [held] at value; cases value; cases resolve
      exact ⟨id,xs,found,rfl,.inr (credit_exists source.1 (view_credit source held))⟩
  obtain ⟨id,xs,open_,rfl,supported⟩ := named
  let pool := Pool.mk id (itemType d src)
  let borrowed := Value.reference (.opaque "destinations" id)
  have change_ : Adds (count d s) (count d (s.set! dst (some borrowed))) (.view pool) := by
    apply issueCredit hit (h.detached (spare seen empty)) (spare seen empty)
    simp only [credit,kind,Slots.set_here room,classify,same,borrowed,↓reduceIte]
    rfl
  exact ⟨h.issueView (cells_iff.mpr open_) (change_.with other),
    change_.local_ (by intro p eq; cases Option.some.inj eq; exact supported)⟩

private theorem smaller {f : Nat → Nat} (xs : List Nat) (keep : Nat → Bool) :
    weight f (xs.filter keep) ≤ weight f xs := by
  induction xs with
  | nil => simp
  | cons i tail ih => cases take : keep i <;> simp [take] <;> omega

private theorem viewCost (held : role d i = some .view) (good : k ≠ .invalid) (notView : ∀ p, k ≠ .view p) :
    cost d s k i = 0 := by
  have missing : credit d s i ≠ some k := by
    simp only [credit,held]
    unfold classify
    split <;> try split
    all_goals intro bad; cases bad
    all_goals first | contradiction | exact good rfl | exact notView _ rfl
  simp [cost,unit,missing]

theorem Ledger.endViews (h : Ledger tags m (plus (count d s) other)) (rule : RemoveViews d row xs)
    (seen : Matches rs args row s) :
    Ledger tags m (plus (count d (moveArgs s xs)) other) ∧ Local (count d s) (count d (moveArgs s xs)) := by
  have after := parkedCount (Scoped.closedOver seen rule.2)
  have le : Below (count d (moveArgs s xs)) (count d s) := fun k => by rw [after]; exact smaller _ _
  have same (k : Credit) (good : k ≠ .invalid) (known : ∀ p, k ≠ .view p) :
      count d (moveArgs s xs) k = count d s k := by
    rw [after]
    symm
    exact Linear.omitZero _ _ _ (fun i hit passed => viewCost (rule.1 i hit (by simpa using passed)) good known)
  have owned (p) := same (.owner p) (by simp) (by simp)
  have issued (p) (i) := same (.ticket p i) (by simp) (by simp)
  refine ⟨⟨?_,?_,?_,?_⟩,fun _ _ quiet => quiet.part le⟩
  · have prior := h.valid
    have lower := le .invalid
    unfold plus at *
    omega
  · intro p; simpa only [plus,owned] using h.owners p
  · intro p live
    apply h.views p
    exact Nat.lt_of_lt_of_le live (Nat.add_le_add_right (le _) _)
  · intro p i; simpa only [plus,issued] using h.tickets p i

end Vive.Core.Reference.Ownership.Arena.Scoped
