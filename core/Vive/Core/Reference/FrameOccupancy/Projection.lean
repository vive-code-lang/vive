-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Storage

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

private def fields (rs : List Record) : Layout → List Nat → Option Layout
  | shape, [] => some shape
  | .product ts, i::rest => ts[i]?.bind fun t => fields rs (layout rs t) rest
  | _, _ => none

def selected (rs : List Record) (a : Fact) (path : PlacePath) : Option Layout := do
  let k ← a.kind
  if path.indirect then
    let .reference t := k | none
    fields rs (layout rs t) path.fieldsRev.reverse
  else fields rs k path.fieldsRev.reverse

private theorem fields_sound (typed : Shaped rs shape value) (ok : fields rs shape indices = some k)
    (read : indices.foldlM (init := value) (fun (row : Value) (i : Nat) => do
      let .record vs := row | throw "reference: expected a record"
      let some v := vs[i]? | throw "reference: invalid field"
      return v) = (Except.ok out : Result Value)) : Shaped rs k out := by
  induction indices generalizing shape value with
  | nil => simp [fields] at ok; cases ok; cases read; exact typed
  | cons i rest ih =>
    cases shape <;> try contradiction
    rename_i ts
    obtain ⟨t,atT,next⟩ := Option.bind_eq_some.mp ok
    cases typed with
    | product width each =>
      obtain ⟨x,fromField,more⟩ := Result.bind_ok read
      dsimp only at fromField
      split at fromField <;> cases fromField
      exact ih (Shaped.field (.product width each) atT ‹_›) next more

theorem Matches.selected (seen : Matches rs args a s) (valid : selected rs a[i]! path = some k)
    (read : readPlace s i path = .ok out) : Shaped rs k out := by
  obtain ⟨kind,src,selection⟩ := Option.bind_eq_some.mp valid
  obtain ⟨root,found,rest⟩ := Result.bind_ok read
  obtain ⟨value,held,chosen⟩ := Result.bind_ok found
  have typed := seen.value (.inr src) held
  cases indirect : path.indirect <;> simp only [indirect,Bool.false_eq_true,↓reduceIte] at selection chosen
  · cases chosen
    exact fields_sound typed selection rest
  · cases kind <;> try contradiction
    cases typed with
    | reference item =>
      cases chosen
      exact fields_sound item selection rest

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
