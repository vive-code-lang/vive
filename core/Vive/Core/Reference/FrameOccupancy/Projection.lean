-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Storage
import Vive.Core.Reference.FrameOccupancy.Ready.Operands

namespace Vive.Core.Reference.FrameOccupancy.Composition

theorem Shaped.field {i : Nat} (product : Shaped rs (.product ts) (.record vs))
    (declared : ts[i]? = some ty) (selected : vs[i]? = some v) : Shaped rs (layout rs ty) v := by
  cases product with
  | product width each =>
    obtain ⟨ti,rfl⟩ := List.getElem?_eq_some_iff.mp declared
    obtain ⟨vi,rfl⟩ := List.getElem?_eq_some_iff.mp selected
    have member := List.getElem_mem (l := ts.zip vs) (show i < (ts.zip vs).length by simp [← width,ti])
    rw [List.getElem_zip] at member
    exact each _ _ member

def selectFields (rs : List Record) : Layout → List Nat → Option Layout
  | shape, [] => some shape
  | .product ts, i::rest => ts[i]?.bind fun t => selectFields rs (layout rs t) rest
  | _, _ => none

def selected (rs : List Record) (a : Fact) (path : PlacePath) : Option Layout := do
  let k ← a.kind
  if path.indirect then
    let .reference t := k | none
    selectFields rs (layout rs t) path.fieldsRev.reverse
  else selectFields rs k path.fieldsRev.reverse

/-- A path admitted by the layout reader projects a concrete value of
    the selected layout. Product arity supplies each physical index. -/
theorem Shaped.projects {value : Value} (typed : Shaped rs shape value) (path : selectFields rs shape indices = some k) :
    ∃ out, readFields value indices = .ok out ∧ Shaped rs k out := by
  induction indices generalizing shape value with
  | nil =>
    simp [selectFields] at path
    subst k
    exact ⟨_, rfl, typed⟩
  | cons i rest ih =>
    cases shape <;> try contradiction
    rename_i ts
    obtain ⟨t, atT, next⟩ := Option.bind_eq_some.mp path
    cases typed with
    | @product _ vs width each =>
      have atV := getElem?_pos vs i (width ▸ (List.getElem?_eq_some_iff.mp atT).1)
      obtain ⟨v, read, shape⟩ := ih (Shaped.field (.product width each) atT atV) next
      refine ⟨v, ?_, shape⟩
      simpa [readFields, List.foldlM_cons, atV, bind, Except.bind, pure, Except.pure] using read

theorem Matches.projects (seen : Matches rs args a s) (valid : selected rs a[i]! path = some k) :
    ∃ out, readPlace s i path = .ok out ∧ Shaped rs k out := by
  obtain ⟨kind, src, selection⟩ := Option.bind_eq_some.mp valid
  obtain ⟨v, held, typed⟩ := seen.operand (.inr src)
  cases indirect : path.indirect <;> simp only [indirect, Bool.false_eq_true, ↓reduceIte] at selection
  · simpa [readPlace, readRoot, held, indirect, bind, Except.bind, pure, Except.pure] using typed.projects selection
  · cases kind <;> try contradiction
    cases typed with
    | reference item =>
      simpa [readPlace, readRoot, held, indirect, bind, Except.bind, pure, Except.pure] using item.projects selection

theorem Matches.selected (seen : Matches rs args a s) (valid : selected rs a[i]! path = some k)
    (read : readPlace s i path = .ok out) : Shaped rs k out := by
  obtain ⟨_, got, shape⟩ := seen.projects valid
  cases Except.ok.inj (got.symm.trans read)
  exact shape

def elements (t : Ty) : Layout → Bool
  | .product ts => ts.all (· == t)
  | .buffer elem | .indexed elem | .cell elem | .slice elem | .cursor elem => elem == t
  | _ => false

def residentOf (rs : List Record) (a : Fact) (t : Ty) : Bool :=
  a.kind.any fun k => match k with
    | .reference u => elements t (layout rs u)
    | _ => elements t k

private theorem elements_sound (typed : Shaped rs shape value) (uniform : elements t shape)
    (read : resident value i = some v) : Shaped rs (layout rs t) v := by
  cases typed <;> try contradiction
  case product ts vs width items =>
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp read
    have inT : i < ts.length := by omega
    have same : ts[i] = t := beq_iff_eq.mp (List.all_eq_true.mp uniform _ (List.getElem_mem inT))
    exact Shaped.field (.product width items) ((getElem?_pos ts i inT).trans (congrArg some same)) read
  case buffer items =>
    cases beq_iff_eq.mp uniform
    exact items _ (Array.mem_of_getElem? read)
  case indexed cells elem n items _ =>
    cases beq_iff_eq.mp uniform
    apply items
    change cells[i]?.join = some v at read
    cases h : cells[i]? <;> simp [h] at read
    exact read ▸ Array.mem_of_getElem? h
  case cell item =>
    cases beq_iff_eq.mp uniform
    have hit := Array.mem_of_getElem? read
    simp only [Array.mem_singleton] at hit
    exact hit.symm ▸ item
  case slice xs elem lo hi items _ =>
    cases beq_iff_eq.mp uniform
    change (xs.toSubarray lo hi)[i]? = some v at read
    by_cases inside : i < (xs.toSubarray lo hi).size
    · rw [getElem?_pos (xs.toSubarray lo hi) i inside] at read
      cases read
      apply items
      have member (sub : Subarray Value) (h : i < sub.size) : sub[i] ∈ sub.array := by
        have lt : sub.start + i < sub.array.size := by
          have := sub.stop_le_array_size
          unfold Subarray.size at h; omega
        exact Array.getElem_mem lt
      have same : (xs.toSubarray lo hi).array = xs := by
        unfold Array.toSubarray; split <;> split <;> rfl
      simpa only [same] using member _ inside
    · rw [getElem?_neg (xs.toSubarray lo hi) i inside] at read; contradiction

theorem Matches.residentOf {i : Nat} (seen : Matches rs args a slots) (valid : residentOf rs a[i]! t)
    (held : slots[i]! = some v) (read : resident v n = some x) : Shaped rs (layout rs t) x := by
  unfold Composition.residentOf at valid
  cases kind : a[i]!.kind <;> simp only [kind,Option.any_none,Option.any_some] at valid
  · contradiction
  rename_i k
  have ok := valid
  obtain ⟨_,same,typed⟩ := Fact.shaped (seen.slot i) (.inr kind)
  cases Option.some.inj (same.symm.trans held)
  cases k <;> try exact elements_sound typed ok read
  cases typed with
  | reference item =>
    apply elements_sound item ok
    rename_i target
    cases target <;> first | exact read | contradiction

end Vive.Core.Reference.FrameOccupancy.Composition
