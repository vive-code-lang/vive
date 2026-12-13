-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Trim
import Vive.Core.Reference.Preparation
import Vive.Core.Reference.Destruction.Inventory
import Vive.Core.Reference.ElementLoan

namespace Vive.Core.Reference.Backing
open Interleaving (valid)

structure Unchanged (m n : Memory) (v : ByteView) : Prop where
  valid : Interleaving.valid n v
  same : n.regions[v.region]! = m.regions[v.region]!

private theorem issued (raw : runOp policy s m (.lendOctets i src) = .ok out) :
    ∃ data : ByteArray, out = ⟨true,s.set! i (some (.byteView ⟨m.regions.size,0,data.size⟩)),
      {m with regions := m.regions.push data}⟩ := by
  obtain ⟨⟨_,_⟩,read,done⟩ := Result.bind_ok raw
  cases done
  obtain ⟨_,_,step⟩ := Result.bind_ok read
  dsimp only at step
  split at step <;> try contradiction
  all_goals
    simp only [pure_bind] at step
    obtain ⟨data,_,done⟩ := Result.bind_ok step
    cases done
    exact ⟨data,rfl⟩

theorem loan (raw : runOp policy s m (.lendOctets i src) = .ok out) :
    ∃ view : ByteView, view.region = .stored m.regions.size ∧ out.slots = s.set! i (some (.byteView view)) := by
  obtain ⟨data,rfl⟩ := issued raw
  exact ⟨_,rfl,rfl⟩

/-- The first free index is outside all earlier occupied regions. -/
theorem fresh (raw : runOp policy s m (.lendOctets i src) = .ok out)
    (bound : i < s.size) (allocated : !m.vacantRegions.contains m.regions.size) :
    ∃ view, out.slots[i]? = some (some (.byteView view)) ∧ view.region = .stored m.regions.size ∧ valid out.mem view := by
  obtain ⟨data,rfl⟩ := issued raw
  refine ⟨⟨m.regions.size,0,data.size⟩,by simp [Array.set!_eq_setIfInBounds,bound],rfl,?_,?_,allocated⟩
  · change m.regions.size < (m.regions.push data).size; simp
  · change 0 + data.size ≤ (m.regions.push data)[m.regions.size]!.size
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_push]

theorem window (parent : valid m view) (formed : view.window start count = some child) :
    valid m child :=
  (ByteView.window_within formed).backed parent

theorem argument {j : Nat} (prepared : prepareCall s args windows = .ok (some (actual,parents)))
    (atArg : args[j]? = some i) (selected : actual[j]? = some (some (.byteView child)))
    (units : ∀ w ∈ windows, w.position = j → w.stride ≤ n)
    (backed : ∀ parent, s[i]! = some (.byteView parent) → valid m (ByteOrigin.extent parent n)) :
    valid m (ByteOrigin.extent child n) := by
  obtain ⟨value,source,part⟩ := prepare_byte_view prepared atArg selected units
  exact part.backed (backed value source)

/-- Arbitrary changes to the store leave self-contained descriptors intact. -/
theorem immutable (held : v.region = .immutable data) (before : valid m v) : Unchanged m n v := by
  constructor
  · simpa only [valid,held,ByteRegion.valid,ByteRegion.get_immutable,ByteRegion.stored?,Option.all] using before
  · rw [held]; rfl

private theorem push (before : valid m v) :
    Unchanged m {m with regions := m.regions.push data} v := by
  rcases v with ⟨r,lo,n⟩
  cases r
  case immutable => exact immutable rfl before
  rename_i i
  obtain ⟨inside,room,used⟩ := before
  change i < m.regions.size at inside
  have same : (m.regions.push data)[i]! = m.regions[i]! := by
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_push,show i ≠ m.regions.size by omega]
  exact ⟨⟨by simp [ByteRegion.valid]; omega,by simpa only [ByteRegion.get_stored,same] using room,used⟩,same⟩

open OctetLifetime in
private theorem endLoan (raw : returnOctets slots m i src edit = .ok (updated,n))
    (safe : ∀ target, readByteView slots i = .ok target → target.region ≠ view.region)
    (before : valid m view) : Unchanged m n view := by
  obtain ⟨target,read,retired,_⟩ := ElementLoan.returned raw
  cases key : target.region with
  | immutable _ => simp [key,ByteRegion.stored?] at retired; subst n; exact ⟨before,rfl⟩
  | stored dst =>
    simp only [key,ByteRegion.stored?,Option.elim] at retired
    subst n
    cases region : view.region with
    | immutable _ => exact immutable region before
    | stored r =>
      have apart : r ≠ dst := fun eq => safe target read (by rw [key,region,eq])
      obtain ⟨data,hit,size⟩ := (valid_iff region).mp before
      have live : (store (reclaimRegion m dst)).read r = some data := by
        change ((store m).retire dst).read r = _
        rw [Store.retire_read,if_neg apart,hit]
      refine ⟨(valid_iff region).mpr ⟨_,live,size⟩,?_⟩
      rw [region]
      exact (Store.payload live).trans (Store.payload hit).symm

private theorem extent_fold (xs : List α) (f : ByteArray → α → ByteArray)
    (same : ∀ x data, (f data x).size = data.size) :
    (xs.foldl f initial).size = initial.size := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,ih,same]

private theorem writes (is : List Nat) (data : ByteArray) (start : Nat) (b : Nat → UInt8) :
    (forIn is data (fun i bytes => pure (.yield (bytes.set! (start + i) (b i)))) : Id ByteArray).size = data.size := by
  induction is generalizing data with
  | nil => rfl
  | cons i is ih =>
    rw [List.forIn_cons]
    change (forIn is (data.set! (start+i) (b i)) _ : Id ByteArray).size = _
    rw [ih]
    simp [ByteArray.size,ByteArray.set!,Array.set!_eq_setIfInBounds]

theorem object_extent (obj : ObjectShape) (data : ByteArray) (off : Nat) (item : Value) :
    (writeObject obj data off item).size = data.size := by
  rw [writeObject.eq_def]
  split
  · apply extent_fold
    rintro ⟨v,i⟩ bs
    exact object_extent _ _ _ _
  · apply extent_fold
    rintro ⟨⟨field,pos⟩,v⟩ bs
    exact object_extent _ _ _ _
  · dsimp only [Id.run,bind,pure]
    rw [Std.Range.forIn_eq_forIn_range']
    apply writes
termination_by sizeOf obj
decreasing_by
  · simp_all; omega
  · have := List.sizeOf_lt_of_mem field.property
    simp_all; omega

private def stable (m : Memory) (out : Effect) := out.mem.regions = m.regions ∧ out.mem.vacantRegions = m.vacantRegions

private theorem ensured (raw : action = Except.ok out) (h : Result.Ensures (stable m) action) : stable m out := by
  unfold Result.Ensures at h; exact h _ raw

private def regular : Op → Bool
  | .object _ | .byteStore .. | .returnOctets .. | .lendOctets .. => false
  | _ => true

private theorem requested (policy : RunPolicy) (m : Memory) (n : Nat) :
    (Reference.request policy m n).2.regions = m.regions ∧
      (Reference.request policy m n).2.vacantRegions = m.vacantRegions := by
  unfold Reference.request; split <;> exact ⟨rfl,rfl⟩

private theorem untouched (raw : runOp policy s m op = .ok out) (other : regular op) : stable m out := by
  cases op <;> try contradiction
  case drop =>
    obtain ⟨v,_,done⟩ := Result.bind_ok raw
    cases done
    obtain ⟨_,checked⟩ := Destruction.inventory_exists v
    rw [Destruction.release_inventory checked]
    exact ⟨rfl,rfl⟩
  case host =>
    obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok raw
    cases done
    exact ⟨rfl,rfl⟩
  case' destination op => cases op
  all_goals
    apply ensured raw
    simp only [runOp,destinationOp,newOwner]
    repeat' first
      | intro _
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
      | exact ⟨rfl,rfl⟩
      | exact requested _ _ _
      | split

theorem unchanged (raw : runOp policy s m op = .ok out) (ordinary : ∀ obj, op ≠ .object obj)
    (noWrite : ∀ d i v l, op ≠ .byteStore d i v l)
    (safe : ∀ i src edit target, op = .returnOctets i src edit → readByteView s i = .ok target → target.region ≠ view.region)
    (before : valid m view) : Unchanged m out.mem view := by
  by_cases merely : regular op
  · obtain ⟨data,occupied⟩ := untouched raw merely
    exact ⟨by simpa only [valid,data,occupied] using before,by rw [data]⟩
  cases op <;> try exact (merely rfl).elim
  all_goals first
    | exact (ordinary _ rfl).elim
    | exact (noWrite _ _ _ _ rfl).elim
    | obtain ⟨_,rfl⟩ := issued raw; exact push before
    | obtain ⟨⟨_,_⟩,ended,done⟩ := Result.bind_ok raw
      cases done
      exact endLoan ended (fun target => safe _ _ _ target rfl) before

theorem kept (raw : runOp policy s m op = .ok out) (ordinary : ∀ obj, op ≠ .object obj)
    (safe : ∀ i src edit target, op = .returnOctets i src edit → readByteView s i = .ok target → target.region ≠ view.region)
    (before : valid m view) : valid out.mem view := by
  by_cases edited : ∃ d i v l, op = .byteStore d i v l
  · obtain ⟨_,_,_,_,rfl⟩ := edited
    obtain ⟨_,_,confined⟩ := Interleaving.observed_store raw
    exact confined.valid before
  exact (unchanged raw ordinary (fun _ _ _ _ eq => edited ⟨_,_,_,_,eq⟩) safe before).valid

/-- Region occupancy and the length of each underlying byte array. -/
structure Extents (m n : Memory) : Prop where
  count : n.regions.size = m.regions.size
  vacant : n.vacantRegions = m.vacantRegions
  extent : ∀ r : ByteRegion, n.regions[r]!.size = m.regions[r]!.size

theorem Extents.ofRegions (data : n.regions = m.regions) (vacant : n.vacantRegions = m.vacantRegions) :
    Extents m n := ⟨by rw [data],vacant,by intro _; rw [data]⟩

theorem Extents.ofWrites (h : Interleaving.Confined allowed m n) : Extents m n :=
  ⟨h.count,by rw [h.frame],h.extent⟩

theorem Extents.backed (h : Extents m n) (before : valid m view) : valid n view := by
  exact ⟨ByteRegion.valid_of_size h.count.symm before.1,by rw [h.extent]; exact before.2.1,
    by rw [h.vacant]; exact before.2.2⟩

private theorem change {m : Memory} (r : ByteRegion) (same : data.size = m.regions[r]!.size) :
    Extents m {m with regions := r.set m.regions data} := by
  apply Extents.ofWrites (Interleaving.replaceRegion ⟨r,0,data.size⟩ same ?_)
  intro i apart
  have late : ¬ i < data.size := by simpa [Interleaving.covers] using apart
  change data.data[i]? = m.regions[r]!.data[i]?
  rw [getElem?_neg data.data i late,getElem?_neg m.regions[r]!.data i (by change ¬i < m.regions[r]!.size; rw [←same]; exact late)]

private theorem object (raw : runOp policy s m (.object op) = .ok out)
    (allocated : (Operation.object op).lend? = none)
    (retired : (Operation.object op).restore? = none) : Extents m out.mem := by
  cases op <;> try contradiction
  case write =>
    obtain ⟨parent,_,next⟩ := Result.bind_ok raw
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done
    · cases done; exact .ofRegions rfl rfl
    simp only [pure_bind] at done
    obtain ⟨_,_,finish⟩ := Result.bind_ok done
    cases finish
    exact change parent.region (object_extent _ _ _ _)
  all_goals
    suffices left : stable m out by exact .ofRegions left.1 left.2
    apply ensured raw
    simp only [runOp,objectOp]
    repeat' first
      | intro _
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
      | exact ⟨rfl,rfl⟩
      | split

theorem extents (raw : runOp policy s m op = .ok out)
    (allocated : op.lend? = none) (retired : op.restore? = none) : Extents m out.mem := by
  by_cases merely : regular op
  · obtain ⟨data,vacant⟩ := untouched raw merely
    exact .ofRegions data vacant
  cases op <;> try exact (merely rfl).elim
  all_goals first
    | exact object raw allocated retired
    | contradiction
    | obtain ⟨_,_,confined⟩ := Interleaving.observed_store raw
      exact .ofWrites confined

theorem lent_kept (raw : runOp policy s m (.object (.lend i src count elem)) = .ok out)
    (before : valid m view) : Unchanged m out.mem view := by
  obtain ⟨_,_,_,_,_,rfl⟩ := ElementLoan.lent raw
  exact push before

theorem restored_kept (raw : runOp policy s m (.object (.restore src i count elem edit)) = .ok out)
    (safe : ∀ target, readByteView s i = .ok target → target.region ≠ view.region)
    (before : valid m view) : Unchanged m out.mem view := by
  obtain ⟨_,ended,_⟩ := ElementLoan.restored raw
  exact endLoan ended safe before

/-- A write preserves the extent of every region. Only a loan return
    can retire the region that backs a live descriptor. -/
theorem persists (raw : runOp policy s m op = .ok out)
    (safe : ∀ i src target, op.restore? = some (i,src) → readByteView s i = .ok target → target.region ≠ view.region)
    (before : valid m view) : valid out.mem view := by
  by_cases access : ∃ o, op = .object o
  · obtain ⟨o,rfl⟩ := access
    cases o <;> first
      | exact (lent_kept raw before).valid
      | exact (restored_kept raw (fun v => safe _ _ v rfl) before).valid
      | exact (object raw rfl rfl).backed before
  apply kept raw (fun a eq => access ⟨a,eq⟩) _ before
  rintro i src _ target rfl read
  exact safe i src target rfl read

end Vive.Core.Reference.Backing
