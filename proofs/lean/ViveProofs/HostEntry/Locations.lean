-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry.Stores
import Vive.Core.Reference.ByteOrigin.Grants

namespace ViveProofs.HostEntry
open Vive.Core Reference
open ByteOrigin (Contains Present)

/-- `Location` identifies the exact byte region of one occurrence
    in a host argument tree. Inputs bind each occurrence separately. -/
def Location (start : Nat) (rows : List Region) (view : ByteView) :=
  ∃ (i : Nat) (r : Region), rows[i]? = some r ∧ view = ⟨start + i, 0, r.data.size⟩

@[simp] theorem Location.nil : ¬ Location n [] v := by simp [Location]

@[simp] theorem Location.singleton : Location n [r] v ↔ v = ⟨n, 0, r.data.size⟩ := by
  constructor
  · rintro ⟨_ | i, r', hit, rfl⟩ <;> cases hit; rfl
  · exact fun eq => ⟨0, r, rfl, eq⟩

theorem Location.append (n : Nat) (xs ys : List Region) (v : ByteView) :
    Location n (xs ++ ys) v ↔ Location n xs v ∨ Location (n + xs.length) ys v := by
  constructor
  · rintro ⟨i, r, hit, rfl⟩
    by_cases left : i < xs.length
    · exact .inl ⟨i, r, by rwa [List.getElem?_append_left left] at hit, rfl⟩
    · rw [List.getElem?_append_right (by omega)] at hit
      exact .inr ⟨_, r, hit, by congr 2; omega⟩
  · rintro (⟨i, r, hit, rfl⟩ | ⟨i, r, hit, rfl⟩)
    · exact ⟨i, r, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1, hit], rfl⟩
    · exact ⟨xs.length + i, r, by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hit],
        by rw [Nat.add_assoc]⟩

private theorem here (v w : ByteView) : Contains (.byteView v) w ↔ w = v :=
  ⟨fun h => by cases h; rfl, fun h => h.symm ▸ .here⟩

private theorem record (xs : List Value) : Contains (.reference (.record xs)) v ↔ ∃ x ∈ xs, Contains x v := by
  constructor
  · intro h
    cases h with
    | ref child => cases child with
      | field hit child => exact ⟨_, hit, child⟩
  · rintro ⟨_, hit, child⟩; exact .ref (.field hit child)

private theorem slice (xs : List Value) : Contains (.slice xs.toArray 0 xs.length) v ↔ ∃ x ∈ xs, Contains x v := by
  constructor
  · intro h
    cases h with
    | slice hit _ _ child => exact ⟨_, List.mem_of_getElem? (by simpa using hit), child⟩
  · rintro ⟨x, hit, child⟩
    obtain ⟨i, hi, found⟩ := List.getElem_of_mem hit
    exact .slice (by simp [hi, found]) (Nat.zero_le i) hi child

theorem Binding.locations (h : Binding rs ty x start val extra) :
    Contains val view ↔ Location start (emissions x) view := by
  induction h using Binding.rec (motive_2 := fun pairs start xs _ _ =>
    (∃ x ∈ xs, Contains x view) ↔ Location start (fields pairs) view)
  case record n r inputs _ _ _ _ arity _ ih =>
    rw [fields_zip _ _ (by simp [arity])] at ih
    simpa [HostEntry.record, emissions, HostEntry.emitted] using ih
  case slice ih => simpa [HostEntry.slice, emissions, HostEntry.emitted] using ih
  case nil => simp [fields, HostEntry.emitted]
  case cons pair _ _ _ _ _ _ head tail left right =>
    rw [fields_cons, Location.append, ←head.size, ←left, ←right]
    simp
  case bytes | mutable | packed | packedEdit | text => simp [emissions, Region.data, here]
  case integer =>
    simp [emissions]
    unfold integerValue
    split <;> intro h <;> cases h
  all_goals simp [emissions]; intro h; cases h

/-- The host supplies inputs for the live parameters in order. -/
def ordinal (ss : List Slot) (i : Nat) := ((ss.take i).filter Slot.live).length

/-- The `i`th slot receives the descriptors of the corresponding
    host input, after the regions of all preceding inputs. -/
def Supplied (ss : List Slot) (xs : List HostInput) (start i : Nat) (v : ByteView) :=
  ∃ s x, ss[i]? = some s ∧ s.live = true ∧ xs[ordinal ss i]? = some x ∧
    Location (start + (emitted (xs.take (ordinal ss i))).length) (emissions x) v

private theorem presentSome (v : Value) : Present (some v) view ↔ Contains v view :=
  ⟨Present.spec, fun h => ⟨_, rfl, h⟩⟩

private theorem presentNone : ¬ Present none v := by simp [Present]

theorem Arguments.locations (h : Arguments rs ss xs start args extra) (i : Nat) :
    Present (args[i]?.getD none) view ↔ Supplied ss xs start i view := by
  induction h generalizing i with
  | nil => simp [Supplied, presentNone]
  | vacant vacant _ ih =>
    cases i <;> simp [Supplied, ordinal, vacant, presentNone, ih]
  | live live input _ ih =>
    cases i <;> simp [Supplied, ordinal, live, HostEntry.emitted, input.size, Nat.add_assoc, presentSome, input.locations, ih]

theorem Initial.locations (h : Initial g d xs args m) (i : Nat) :
    Present args[i]! v ↔ Supplied d.args xs g.byteData.size i v := by
  obtain ⟨_, init, _⟩ := h
  simpa [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using init.locations (view := v) i

theorem Supplied.location (h : Supplied ss xs start i view) : Location start (emitted xs) view := by
  obtain ⟨_, x, _, _, hit, within⟩ := h
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp hit
  have split_ : xs = xs.take (ordinal ss i) ++ (x :: xs.drop (ordinal ss i + 1)) := by
    rw [←eq, ←List.drop_eq_getElem_cons hi, List.take_append_drop]
  rw [split_, emitted, List.flatMap_append, List.flatMap_cons, Location.append]
  exact .inr ((Location.append _ _ _ _).mpr (.inl within))

theorem Location.region (h : Location 0 rows v) :
    ∃ r, Origin rows v r ∧ v.start = 0 ∧ v.length = r.data.size := by
  obtain ⟨i, r, hit, rfl⟩ := h
  exact ⟨r, ⟨i,by simp,hit⟩, rfl, rfl⟩

theorem Location.backed (h : Location 0 rows v) : Interleaving.valid (memory rows) v := by
  obtain ⟨r, ⟨i,reg,hit⟩, first, size⟩ := h.region
  have payload : (memory rows).regions[i]? = some r.data := by simp [memory, hit]
  obtain ⟨bound, eq⟩ := Array.getElem?_eq_some_iff.mp payload
  unfold Interleaving.valid
  rw [reg]
  refine ⟨bound, ?_, ?_⟩
  · rw [first, size, ByteRegion.get_stored, getElem!_pos (memory rows).regions i bound, eq, Nat.zero_add]
    exact Nat.le_refl _
  simp [memory,ByteRegion.stored?]

theorem Supplied.table (h : Supplied ss xs g.byteData.size i v) : Location 0 (HostEntry.table g xs) v :=
  (Location.append _ _ _ _).mpr (.inr (by simpa [literals] using h.location))

theorem Initial.backing (init : Initial g d xs args m) : ByteOrigin.Backing g args m := by
  rw [init.memory]
  refine ⟨fun i _ read => ((init.locations i).mp read).table.backed, ?_⟩
  intro i data hit
  apply Location.backed
  apply (Location.append _ _ _ _).mpr
  left
  exact ⟨i, .bytes ⟨data⟩, by simp [literals, hit], by simp [Region.data, ByteArray.size]⟩

theorem Initial.packed (init : Initial g d xs args m) : (OctetLifetime.store m).Packed := by
  rw [init.memory]
  constructor <;> simp [OctetLifetime.Store.Bounded, OctetLifetime.store, HostEntry.memory]

private theorem Binding.ordinary (h : Binding rs ty x start val extra) : ty.isTypedView = false := by
  cases h <;> try rfl
  case slice => cases ty <;> first | rfl | contradiction

private theorem Arguments.ordinary {i : Nat} {s : Slot} (bound : Arguments rs ss xs start args extra)
    (slot : ss[i]? = some s) (live : s.live) : s.ty.isTypedView = false := by
  induction bound generalizing i with
  | nil => simp at slot
  | vacant empty _ ih =>
    cases i
    · cases slot; rw [empty] at live; contradiction
    · exact ih slot
  | live _ input _ ih =>
    cases i
    · cases slot; exact input.ordinary
    · exact ih slot

theorem Initial.unit [ByteOrigin.Measure] {q : CheckedProc} (init : Initial g q.decl xs args m) (hit : Present args[i]! v) :
    ByteOrigin.stride g q i = 1 := by
  obtain ⟨s, _, at_, live, _⟩ := (init.locations _).mp hit
  obtain ⟨_, bound, _⟩ := init
  apply ByteOrigin.stride_one
  rw [ByteOrigin.formalSlot at_]
  simp [ByteOrigin.ordinary, bound.ordinary at_ live]

/-- Host arguments supply complete byte intervals. Callees can
    interpret those intervals as objects of a declared element type. -/
theorem Initial.measured [ByteOrigin.Measure] {q : CheckedProc} (init : Initial g q.decl xs args m) :
    ByteOrigin.Backing g args m (ByteOrigin.stride g q) :=
  ⟨fun i v h => by simpa only [init.unit h, ByteOrigin.extent_one] using init.backing.args i v h, init.backing.literals⟩

end ViveProofs.HostEntry
