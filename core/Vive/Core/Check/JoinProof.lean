-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Join.Slots

/-! A production merge of two arrival frames. Its rank decreases on
    each revision. For shaped frames the merge decides the principal
    pointwise weakening. -/

namespace Vive.Core.Check

open Typing Join
open Analysis (Domain)

private abbrev Joined := MProd Bool Live

private def update (old : Live) (i : Nat) (z : Joined) (t : SlotState) :=
  if old[i]! != t then (⟨true, z.2.set! i t⟩ : Joined) else z

private def visit (slots : Array Slot) (old incoming : Live) (i : Nat) (z : Joined) :
    Result (ForInStep (Joined)) := do
  let t ← choose slots i old[i]! incoming[i]!
  return .yield (update old i z t)

private theorem scalar_permissions (slot : Slot) (h : slot.ty.isScalar) :
    slot.ty.isLoan = false ∧ slot.canForget := by
  cases t : slot.ty <;> simp only [t, Ty.isScalar,Bool.false_eq_true] at h
  all_goals simp only [Slot.canForget,Ty.isLoan,t,Bool.or_eq_true,true_and]; exact .inr rfl

private theorem different_of_unabsorbed (h : ¬absorbsArrival slot a b) : a != b := by
  apply bne_iff_ne.mpr
  intro eq
  apply h
  unfold absorbsArrival withPtrEq
  exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true eq))

private theorem choose_absorbed {slots : Array Slot} {i : Nat}
    (h : absorbsArrival slots[i]! a b) : choose slots i a b = .ok a := by
  unfold absorbsArrival withPtrEq at h
  rcases Bool.or_eq_true_iff.mp h with scalar | eq
  · obtain ⟨maybe,allowed⟩ := Bool.and_eq_true_iff.mp scalar
    cases a <;> try contradiction
    obtain ⟨loan,forget⟩ := scalar_permissions slots[i]! allowed
    simp [choose,joinDifferent, inline, loan, forget, pure, Except.pure, bind, Except.bind]
  · have eq := of_decide_eq_true eq
    simp [choose, eq]

private theorem scalar_merge {slots : Array Slot} {i : Nat} {a b : SlotState}
    (known : definiteScalar slots[i]! a) :
    joinDifferent slots i a b = .ok .maybeScalar ∧ a != .maybeScalar := by
  obtain ⟨plain,scalar⟩ := Bool.and_eq_true_iff.mp known
  obtain ⟨loan,forget⟩ := scalar_permissions slots[i]! scalar
  cases a <;> try contradiction
  all_goals simp [joinDifferent, inline, loan, forget, pure, Except.pure, bind, Except.bind]

private theorem scan_eq (z : Joined) (fits : i + count = slots.size) :
    joinLive.scan slots (fun k => old[k.val]!) (fun k => incoming[k.val]!) i z.1 z.2 =
      (do let ⟨changed, result⟩ ← forIn (List.range' i count) z (visit slots old incoming)
          return if changed then some result else none) := by
  induction count generalizing i z with
  | zero =>
    rw [joinLive.scan, dif_neg (by omega)]
    cases z; rfl
  | succ n ih =>
    have rest : i + 1 + n = slots.size := by omega
    have inside : i < slots.size := by omega
    rw [joinLive.scan, dif_pos inside, List.range', List.forIn_cons, visit]
    rw [←getElem!_pos slots i inside]
    by_cases h : absorbsArrival slots[i]! old[i]! incoming[i]!
    · rw [choose_absorbed h]
      simp [h, update, pure, Except.pure, bind, Except.bind]
      exact ih z rest
    · have diff := different_of_unabsorbed h
      simp only [choose, if_neg h, if_pos diff]
      by_cases scalar : definiteScalar slots[i]! old[i]!
      · obtain ⟨merged,changed⟩ := scalar_merge (b := incoming[i]!) scalar
        simp only [scalar, merged, pure, Except.pure, bind, Except.bind, update, changed, if_true]
        exact ih ⟨true,z.2.set! i .maybeScalar⟩ rest
      rw [if_neg scalar]
      cases joinDifferent slots i old[i]! incoming[i]! with
      | error => rfl
      | ok t =>
        simp only [pure, Except.pure, bind, Except.bind, update]
        split
        · exact ih ⟨true, z.2.set! i t⟩ rest
        · exact ih z rest

private theorem skip_absorbed (slots : Array Slot) (a b : Fin slots.size → SlotState)
    (i : Nat) (old : Live) :
    let first := joinLive.firstPending slots a b i
    (if first == slots.size then .ok none else joinLive.scan slots a b first false old) =
      joinLive.scan slots a b i false old := by
  dsimp only
  by_cases h : i < slots.size
  · rw [joinLive.firstPending, dif_pos h]
    by_cases same : absorbsArrival slots[i] (a ⟨i,h⟩) (b ⟨i,h⟩)
    · rw [if_pos same, skip_absorbed slots a b (i+1)]
      conv => rhs; rw [joinLive.scan, dif_pos h]
      simp only [same, ↓reduceIte]
    · rw [if_neg same]
      simp [Nat.ne_of_lt h]
  · rw [joinLive.firstPending, dif_neg h]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [joinLive.scan, dif_neg h]
    rfl
termination_by slots.size - i

private theorem walk_eq :
    joinLive slots old incoming =
      (do let ⟨changed, result⟩ ← forIn (List.range' 0 slots.size) (⟨false, old⟩ : Joined) (visit slots old incoming)
          return if changed then some result else none) := by
  have same (s : Live) (width : slots.size ≤ s.size) :
      (fun i : Fin slots.size => s[i.val]'(by omega)) = (fun i => s[i.val]!) :=
    funext fun i => (getElem!_pos s i.val (by omega)).symm
  unfold joinLive
  split
  · rename_i h
    dsimp only [withPtrEq, Thunk.get, Thunk.mk]
    rw [skip_absorbed, same old h.1, same incoming h.2]
    exact scan_eq ⟨false, old⟩ (Nat.zero_add _)
  · exact scan_eq ⟨false, old⟩ (Nat.zero_add _)

private structure Progress (slots : Array Slot) (old incoming : Live) (i : Nat) (z : Joined) : Prop where
  length : z.2.size = old.size
  flag : z.1 = true ↔ z.2 ≠ old
  prior : ∀ k < i, choose slots k old[k]! incoming[k]! = .ok z.2[k]!
  rest : ∀ k, i ≤ k → z.2[k]! = old[k]!

private theorem at_start : Progress slots old incoming 0 (⟨false, old⟩ : Joined) :=
  ⟨rfl, by simp, by omega, by intros; rfl⟩

private theorem Progress.next (h : Progress slots old incoming i z) (bound : i < old.size)
    (selected : choose slots i old[i]! incoming[i]! = .ok t) :
    Progress slots old incoming (i+1) (update old i z t) := by
  unfold update
  by_cases new : old[i]! ≠ t
  · rw [if_pos (bne_iff_ne.mpr new)]
    have inside : i < z.2.size := by rwa [h.length]
    have chosen : (z.2.set! i t)[i]! = t := by simp [inside, getElem!_def, Array.getElem?_setIfInBounds]
    have kept : ∀ j ≠ i, (z.2.set! i t)[j]! = z.2[j]! := by
      intro j ne
      simp [Array.set!, getElem!_def, Array.getElem?_setIfInBounds, Ne.symm ne]
    refine ⟨by simp [h.length], ?_, ?_, ?_⟩
    · simp only [true_iff]
      intro eq
      exact new (by rw [← eq]; exact chosen)
    · intro k lt
      by_cases same : k = i
      · subst k; simpa only [chosen] using selected
      simpa only [kept _ same] using h.prior k (by omega)
    · intro k ge
      exact (kept k (by omega)).trans (h.rest k (by omega))
  · have same : old[i]! = t := by simpa using new
    simp [same]
    refine ⟨h.length, h.flag, ?_, fun k ge => h.rest k (by omega)⟩
    intro k lt
    by_cases hit : k = i
    · subst k; rw [h.rest i (by omega), same]; simpa [same] using selected
    exact h.prior _ (by omega)

private theorem walk_ok (h : Progress slots old incoming i z) (bound : i + count ≤ old.size)
    (result : forIn (List.range' i count) z (visit slots old incoming) = .ok finish) :
    Progress slots old incoming (i + count) finish := by
  induction count generalizing i z with
  | zero => cases Except.ok.inj result; exact h
  | succ n ih =>
    rw [List.range', List.forIn_cons] at result
    obtain ⟨step, ok, rest⟩ := Result.bind_ok result
    obtain ⟨t, chosen, moved⟩ := Result.bind_ok ok
    cases Except.ok.inj moved
    have updated := h.next (by omega) chosen
    have next := ih updated (by omega) rest
    rw [show i + (n + 1) = i + 1 + n by omega]
    exact next

theorem joinLive_selected {result : Option Live} (width : old.size = slots.size) (hit : joinLive slots old incoming = .ok result) :
    (result.getD old).size = old.size ∧ (result.isSome ↔ result.getD old ≠ old) ∧
      ∀ i < slots.size, choose slots i old[i]! incoming[i]! = .ok (result.getD old)[i]! := by
  rw [walk_eq] at hit
  obtain ⟨⟨changed, row⟩, visited, out⟩ := Result.bind_ok hit
  obtain ⟨size, flag, prior, _⟩ := walk_ok at_start (by omega) visited
  simp only [Nat.zero_add] at prior
  cases changed <;> cases Except.ok.inj out
  · simp at flag
    subst row
    exact ⟨rfl, by simp, prior⟩
  · exact ⟨size, flag, prior⟩

private theorem vote (h : choose slots i a b = .ok t) : a = t ∨ slotRank slots.size t < slotRank slots.size a := by
  unfold choose at h
  split at h
  · exact joinDifferent_rank h
  · exact .inl (Except.ok.inj h)

private def weight (n : Nat) (xs : List SlotState) := (xs.map (slotRank n)).sum

def frameRank (n : Nat) (s : Live) := weight n s.toList

theorem frameRank_bound (n : Nat) (s : Live) : frameRank n s ≤ s.size * (n+3) := by
  have bound (xs : List SlotState) : weight n xs ≤ xs.length * (n+3) := by
    induction xs with
    | nil => simp [weight]
    | cons x xs ih =>
      simpa [weight, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (slotRank_bound n x) ih
  simpa [frameRank] using bound s.toList

private theorem weight_improves {a b : List SlotState} (length : a.length = b.length)
    (each : ∀ (i : Nat) x y, a[i]? = some x → b[i]? = some y → x = y ∨ slotRank n y < slotRank n x) :
    a = b ∨ weight n b < weight n a := by
  induction a generalizing b with
  | nil => cases b <;> first | exact .inl rfl | contradiction
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      have first := each 0 x y rfl rfl
      have tail := ih (b := ys) (by simpa using length) (fun i v w hv hw => each (i+1) v w hv hw)
      rcases first with rfl | lt <;> rcases tail with rfl | more
      · exact .inl rfl
      all_goals right; simp only [weight, List.map_cons, List.sum_cons] at *; omega

/-- Each revision made by the production join spends at least one rank
    unit. The only premise on the previous input is its declared width. -/
theorem joinLive_strict (width : old.size = slots.size) (hit : joinLive slots old incoming = .ok (some updated)) :
    updated.size = slots.size ∧ frameRank slots.size updated < frameRank slots.size old := by
  obtain ⟨len, flag, prior⟩ := joinLive_selected width hit
  simp only [Option.getD_some] at len flag prior
  refine ⟨len.trans width, ?_⟩
  have changed := flag.mp rfl
  rcases weight_improves (n := slots.size) (a := old.toList) (b := updated.toList)
      (by simp [len]) (by
        intro i x y a b
        rw [Array.getElem?_toList] at a b
        have check := prior i (width ▸ (Array.getElem?_eq_some_iff.mp a).1)
        simp [getElem!_def, a, b] at check
        exact vote check) with same | lt
  · exact (changed (Array.toList_inj.mp same.symm)).elim
  exact lt

private theorem walk_complete (can : ∀ k < slots.size, ∃ t, choose slots k old[k]! incoming[k]! = .ok t)
    (bound : i + count ≤ slots.size) (z : Joined) :
    ∃ finish, forIn (List.range' i count) z (visit slots old incoming) = .ok finish := by
  induction count generalizing i z with
  | zero => exact ⟨z,rfl⟩
  | succ n ih =>
    rw [List.range',List.forIn_cons]
    obtain ⟨t,ok⟩ := can i (by omega)
    have h : visit slots old incoming i z = .ok (.yield (update old i z t)) := by rw [visit,ok]; rfl
    rw [h]
    exact ih (i := i+1) (by omega) _

private theorem joinLive_complete
    (can : ∀ k < slots.size, ∃ t, mergeSlot slots[k]! slots.size old[k]! incoming[k]! = some t) :
    ∃ out, joinLive slots old incoming = .ok out := by
  rw [walk_eq]
  have atIndex (i : Nat) (lt : i < slots.size) : ∃ t, choose slots i old[i]! incoming[i]! = .ok t := by
    obtain ⟨t,hit⟩ := can i lt
    rw [← choose_eq] at hit
    cases h : choose slots i old[i]! incoming[i]! <;> first | exact ⟨_,rfl⟩ | rw [h] at hit; contradiction
  obtain ⟨⟨changed,row⟩,hit⟩ := walk_complete atIndex (i := 0) (count := slots.size) (by omega) ⟨false,old⟩
  rw [hit]
  exact ⟨_,rfl⟩

/-- Pointwise principal order on production frames. -/
def frames (slots : Array Slot) := Domain.arrays fun i => States.domain (slots[i]?.getD default) slots.size

theorem frames_iff (width : a.size = slots.size) :
    (frames slots).le a b ↔ b.size = slots.size ∧
      ∀ i < slots.size, States.Below slots[i]! slots.size a[i]! b[i]! := by
  unfold frames
  rw [Domain.arrays_iff]
  constructor
  · rintro ⟨len,each⟩
    refine ⟨by omega,fun i hi => ?_⟩
    have ha : i < a.size := by omega
    have hb : i < b.size := by omega
    simpa [States.domain,getElem!_def,hi,ha,hb] using each i _ _ (getElem?_pos a i ha) (getElem?_pos b i hb)
  rintro ⟨len,each⟩
  refine ⟨by omega,?_⟩
  intro i x y hx hy
  have hi : i < slots.size := width ▸ (Array.getElem?_eq_some_iff.mp hx).1
  simpa [States.domain,hi,getElem!_def,hx,hy] using each i hi

/-- When two arrival frames have a common typed context, the actual
    join succeeds, covers both inputs and lies below that context. -/
theorem joinLive_least (width : upper.size = slots.size)
    (left : (frames slots).le old upper) (right : (frames slots).le incoming upper) :
    ∃ out, joinLive slots old incoming = .ok out ∧
      (frames slots).le old (out.getD old) ∧ (frames slots).le incoming (out.getD old) ∧
      (frames slots).le (out.getD old) upper := by
  have a := ((Domain.arrays_iff _).mp left).1.trans width
  have b := ((Domain.arrays_iff _).mp right).1.trans width
  have both (i : Nat) (hi : i < slots.size) := mergeSlot_least
    (((frames_iff a).mp left).2 i hi) (((frames_iff b).mp right).2 i hi)
  obtain ⟨out,done⟩ := joinLive_complete (slots := slots) (old := old) (incoming := incoming)
    (by intro i hi; obtain ⟨t,h,_⟩ := both i hi; exact ⟨t,h⟩)
  obtain ⟨size,_,each⟩ := joinLive_selected a done
  have w := size.trans a
  have joined (i : Nat) (hi : i < slots.size) :
      let below := States.Below slots[i]! slots.size
      let t := (out.getD old)[i]!
      below old[i]! t ∧ below incoming[i]! t ∧ below t upper[i]! := by
    obtain ⟨t,h,bounds⟩ := both i hi
    rw [← choose_eq,each i hi] at h
    cases Option.some.inj h
    exact bounds
  exact ⟨out,done,(frames_iff a).mpr ⟨w,fun i hi => (joined i hi).1⟩,
    (frames_iff b).mpr ⟨w,fun i hi => (joined i hi).2.1⟩,
    (frames_iff w).mpr ⟨width,fun i hi => (joined i hi).2.2⟩⟩

def MergeableFrame (slots : Array Slot) (row : Live) : Prop :=
  row.size = slots.size ∧ ∀ i < slots.size, Mergeable slots[i]! slots.size row[i]!

/-- For frames with the declared shapes, an accepted join is a common
    upper bound and is minimal among all possible typings of both inputs. -/
theorem joinLive_principal (a : MergeableFrame slots old) (b : MergeableFrame slots incoming)
    (hit : joinLive slots old incoming = .ok out) :
    let t := out.getD old
    let d := frames slots
    d.le old t ∧ d.le incoming t ∧ ∀ u, d.le old u → d.le incoming u → d.le t u := by
  obtain ⟨size,_,each⟩ := joinLive_selected a.1 hit
  have bounds (i : Nat) (hi : i < slots.size) :
      let below := States.Below slots[i]! slots.size
      let x := (out.getD old)[i]!
      below old[i]! x ∧ below incoming[i]! x := by
    apply mergeSlot_sound (a.2 i hi) (b.2 i hi)
    rw [← choose_eq,each i hi]; rfl
  have width := size.trans a.1
  refine ⟨(frames_iff a.1).mpr ⟨width,fun i hi => (bounds i hi).1⟩,
    (frames_iff b.1).mpr ⟨width,fun i hi => (bounds i hi).2⟩,?_⟩
  intro upper l r
  obtain ⟨_,h,_,_,least⟩ := joinLive_least ((frames_iff a.1).mp l).1 l r
  cases Except.ok.inj (hit.symm.trans h)
  exact least

theorem MergeableFrame.weaken (valid : MergeableFrame slots s) (step : (frames slots).le s t) :
    MergeableFrame slots t := by
  obtain ⟨len,bounds⟩ := (frames_iff valid.1).mp step
  exact ⟨len,fun i hi => (valid.2 i hi).weaken (bounds i hi)⟩

theorem joinLive_stable (width : old.size = slots.size) (fits : (frames slots).le incoming old) :
    joinLive slots old incoming = .ok none := by
  let d := frames slots
  obtain ⟨out,h,l,_,r⟩ := joinLive_least width (d.refl old) fits
  have eq := d.antisymm r l
  have stable := (joinLive_selected width h).2.1
  cases out with
  | none => exact h
  | some t => exact (stable.mp rfl eq).elim

theorem joinLive_stable_iff (a : MergeableFrame slots old) (b : MergeableFrame slots incoming) :
    joinLive slots old incoming = .ok none ↔ (frames slots).le incoming old :=
  ⟨fun hit => (joinLive_principal a b hit).2.1,joinLive_stable a.1⟩

/-- Conflicts from the source join exclude every declarative upper
    bound of the right width, even for malformed input states. -/
theorem joinLive_conflict (bad : joinLive slots old incoming = .error e) (width : upper.size = slots.size)
    (left : (frames slots).le old upper) (right : (frames slots).le incoming upper) : False := by
  obtain ⟨_,ok,_⟩ := joinLive_least width left right
  rw [bad] at ok
  contradiction

theorem joinLive_changes (width : old.size = slots.size) (hit : joinLive slots old incoming = .ok (some updated)) :
    updated.size = slots.size ∧ old ≠ updated ∧ ∀ i < slots.size, old[i]! ≠ updated[i]! →
      joinDifferent slots i old[i]! incoming[i]! = .ok updated[i]! := by
  obtain ⟨len,changed,each⟩ := joinLive_selected width hit
  simp only [Option.getD_some] at len changed each
  refine ⟨len.trans width,(changed.mp rfl).symm,?_⟩
  intro i ix diff
  have choice := each i ix
  unfold choose at choice
  split at choice
  · exact choice
  exact (diff (Except.ok.inj choice)).elim

end Vive.Core.Check
