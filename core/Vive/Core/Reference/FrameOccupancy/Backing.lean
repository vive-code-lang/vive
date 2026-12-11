-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Memory
import Vive.Core.Reference.Operations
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
    valid m child := by
  obtain ⟨same,_,bounded⟩ := ByteView.window_within formed
  unfold valid at *
  rw [same]
  exact ⟨parent.1,Nat.le_trans bounded parent.2.1,parent.2.2⟩

theorem argument {j : Nat} (prepared : prepareCall s args windows = .ok (some (actual,parents)))
    (atArg : args[j]? = some i) (selected : actual[j]? = some (some (.byteView child)))
    (backed : ∀ parent, s[i]! = some (.byteView parent) → valid m parent) :
    valid m child := by
  obtain ⟨value,source,same,_,bounded⟩ := prepare_byte_view prepared atArg selected
  have parent := backed value source
  unfold valid at *
  rw [same]
  exact ⟨parent.1,Nat.le_trans bounded parent.2.1,parent.2.2⟩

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

private theorem retain {r : Nat} {xs : Array ByteArray} (bound : r < xs.size) (other : r ≠ xs.size-1) :
    r < xs.pop.size ∧ xs.pop[r]! = xs[r]! := by
  have kept : r < xs.pop.size := by simp; omega
  exact ⟨kept,by rw [getElem!_pos xs.pop r kept,getElem!_pos xs r bound,Array.getElem_pop]⟩

/-- Removing vacant trailing regions never renumbers an occupied region. -/
private theorem trim {m : Memory} {first last : MProd (Array ByteArray) (Std.HashSet Nat)} {ticks : List Nat}
    {step : Nat → _ → Result (ForInStep (MProd (Array ByteArray) (Std.HashSet Nat)))}
    (work : (forIn ticks first step : Result _) = .ok last)
    (start : Unchanged m {m with regions := first.fst,vacantRegions := first.snd} v)
    (keep : ∀ i a b, Unchanged m {m with regions := a.fst,vacantRegions := a.snd} v → step i a = .ok b →
      match b with | .done c | .yield c => Unchanged m {m with regions := c.fst,vacantRegions := c.snd} v) :
    Unchanged m {m with regions := last.fst,vacantRegions := last.snd} v := by
  induction ticks generalizing first with
  | nil => cases work; exact start
  | cons i rest ih =>
    rw [List.forIn_cons] at work
    obtain ⟨b,moved,next⟩ := Result.bind_ok work
    have after := keep i _ _ start moved
    cases b with
    | done => cases next; exact after
    | yield => exact ih next after

private theorem endLoan (raw : returnOctets slots m i src edit = .ok (updated,n))
    (safe : ∀ target, readByteView slots i = .ok target → target.region ≠ view.region)
    (before : valid m view) : Unchanged m n view := by
  obtain ⟨target,read,rest⟩ := Result.bind_ok raw
  obtain ⟨v,_,rest⟩ := Result.bind_ok rest
  rcases view with ⟨key,lo,len⟩
  cases key
  case immutable => exact immutable rfl before
  rename_i r
  cases edit <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,pure_bind] at rest
  case' true =>
    cases v <;> try contradiction
    simp only [pure_bind] at rest
  all_goals
    cases key : target.region with
    | immutable _ =>
      simp only [key,ByteRegion.stored?] at rest
      cases rest
      exact ⟨before,rfl⟩
    | stored dst =>
      simp only [key,ByteRegion.stored?] at rest
      have diff : dst ≠ r := fun eq => safe target read (by simp [key,eq])
      obtain ⟨bound,room,used⟩ := before
      change r < m.regions.size at bound
      split at rest
      · rename_i endAt
        obtain ⟨⟨_,_⟩,progress,done⟩ := Result.bind_ok rest
        cases done
        rw [Std.Range.forIn_eq_forIn_range'] at progress
        refine trim (m := m) (v := ⟨.stored r,lo,len⟩) progress ?_ ?_
        · obtain ⟨kept,same⟩ := retain bound (by have := beq_iff_eq.mp endAt; omega)
          exact ⟨⟨kept,by simpa only [ByteRegion.get_stored,same] using room,used⟩,same⟩
        intro tick ⟨xs,free⟩ b ⟨⟨bound,room,used⟩,original⟩ ran
        dsimp only at ran
        split at ran
        · cases ran; exact ⟨⟨bound,room,used⟩,original⟩
        rename_i vacant
        cases ran
        have apart : r ≠ xs.size-1 := by
          intro same
          change (!free.contains r) = true at used
          exact vacant (same ▸ used)
        obtain ⟨kept,same⟩ := retain bound apart
        refine ⟨⟨kept,by simpa only [ByteRegion.get_stored,same] using room,?_⟩,same.trans original⟩
        simpa [ByteRegion.stored?,Std.HashSet.contains_erase,Ne.symm apart] using used
      · cases rest
        have same : (m.regions.set! dst ByteArray.empty)[r]! = m.regions[r]! := by
          simp [Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,diff]
        refine ⟨⟨by simpa [ByteRegion.valid,Array.set!_eq_setIfInBounds] using bound,by simpa only [ByteRegion.get_stored,same] using room,?_⟩,same⟩
        simpa [ByteRegion.stored?,Std.HashSet.contains_insert,diff] using used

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
