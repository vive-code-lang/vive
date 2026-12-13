-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Trim
import Vive.Core.CopyMemory
import Vive.Core.Reference.Library.ByteCopy.Model
import Vive.Core.Reference.Library.ByteCopy.Transfer.Model

namespace Vive.Core.Reference.Library.ByteCopy.Loan

def resident (data : ByteArray) := data.data.map Value.octet
def issued (m : Memory) (data : ByteArray) := {m with regions:=m.regions.push data}
def view (m : Memory) (data : ByteArray) : ByteView := ⟨m.regions.size,0,data.size⟩

private theorem fold (xs : List UInt8) (first : ByteArray) :
    (xs.map Value.octet).foldlM pushOctet first = .ok ⟨first.data ++ xs.toArray⟩ := by
  induction xs generalizing first with
  | nil => simp [pure,Except.pure]
  | cons x xs ih =>
    rw [List.map_cons,List.foldlM_cons]
    change (xs.map Value.octet).foldlM pushOctet (first.push x) = _
    rw [ih]
    congr 2
    apply Array.toList_inj.mp; simp [ByteArray.push,List.append_assoc]

private theorem material (data : ByteArray) :
    (resident data).toSubarray.foldlM pushOctet (ByteArray.emptyWithCapacity (resident data).toSubarray.size) = .ok data := by
  unfold Subarray.foldlM
  rw [Array.foldlM_start_stop,←Array.foldlM_toList]
  have full : (data.data.toList.map Value.octet).take data.data.size = data.data.toList.map Value.octet :=
    List.take_of_length_le (by simp)
  simp [resident,ByteArray.emptyWithCapacity,Array.toSubarray,full,fold]

theorem lend (held : liveAt s root = .ok (.buffer capacity (resident xs))) :
    runOp policy s m (.lendOctets dst root) =
      .ok ⟨true,s.set! dst (some (.byteView (view m xs))),issued m xs⟩ := by
  simp only [runOp,lendOctets,held,bind,Except.bind,pure,Except.pure,material]
  rfl

private theorem trimmed (m : Memory) (tail : m.vacantRegions.contains (m.regions.size-1)=false) :
    forIn (m:=Result) [:m.vacantRegions.size] (OctetLifetime.store m) OctetLifetime.Store.tick =
      .ok (OctetLifetime.store m) := by
  rw [Std.Range.forIn_eq_forIn_range']
  cases List.range' _ _ _ with
  | nil => rfl
  | cons x xs => simp [List.forIn_cons,OctetLifetime.Store.tick,OctetLifetime.Store.last,OctetLifetime.store,tail,bind,pure,Except.bind,Except.pure]

theorem reclaim (tail : m.vacantRegions.contains (m.regions.size-1)=false)
    (loan : readByteView s dst = .ok (view m old)) (held : liveAt s root = .ok (.buffer capacity xs)) :
    runOp policy s (issued m written) (.returnOctets dst root true) =
      .ok ⟨true,s.set! root (some (.buffer capacity (resident written))),m⟩ := by
  have region : (view m old).region.stored? = some m.regions.size := rfl
  have payload : (issued m written).regions[(view m old).region]! = written := by
    change (m.regions.push written)[m.regions.size]! = written
    rw [getElem!_pos _ _ (by simp)];simp
  simp only [runOp,returnOctets,loan,held,region,payload,bind,Except.bind,pure,Except.pure,
    Bool.not_true,Bool.false_eq_true,↓reduceIte]
  simp only [issued,Array.size_push,beq_self_eq_true,↓reduceIte,Array.pop_push]
  erw [trimmed m tail]
  rfl
/-! A completed field copy writes exactly its contiguous destination
    window. Mapping the result back to residents preserves both ends. -/
open CopyBytes

private theorem splice (xs ys : Array α) (j : Nat) (v : α) (len : ys.size = j) (inside : j < xs.size) :
    (ys ++ xs.extract j xs.size).set! j v = ys.push v ++ xs.extract (j+1) xs.size := by
  subst j
  let tail := xs.extract ys.size xs.size
  have all : (ys ++ tail).size = xs.size := by simp [tail]; omega
  have hit : ys.size < (ys ++ tail).size := by omega
  change (ys ++ tail).set! _ _ = _
  rw [Array.set!_eq_setIfInBounds,Array.setIfInBounds,dif_pos hit,Array.set_eq_push_extract_append_extract,
    Array.extract_append_left,Array.extract_size,all,Array.extract_append]
  rw [Array.extract_empty_of_size_le_start (Nat.le_succ _),Array.empty_append]
  simp [tail,Nat.add_sub_cancel_left,Nat.add_sub_of_le (Nat.le_of_lt inside)]

private def prefix_ (f : Nat → UInt8) (n : Nat) := ((List.range n).map f).toArray
private theorem written (xs : ByteArray) (f : Nat → UInt8) (n : Nat) (bound : i+n≤xs.data.size) :
    (writeBytes xs i f n).data = xs.data.extract 0 i ++ prefix_ f n ++ xs.data.extract (i+n) xs.data.size := by
  induction n with
  | zero => simp [writeBytes,prefix_,Nat.max_eq_right (show i≤xs.data.size by omega)]
  | succ n ih =>
    have len : (xs.data.extract 0 i ++ prefix_ f n).size = i+n := by simp [prefix_]; omega
    have one : prefix_ f (n+1) = (prefix_ f n).push (f n) := by simp [prefix_,List.range_succ]
    change (writeBytes xs i f n).data.set! (i+n) (f n) = _
    rw [ih (by omega),splice _ _ _ _ len (by omega),one,Array.append_push,Nat.add_assoc]

theorem snapshot (xs : ByteArray) (f : Nat → UInt8) (n : Nat) (bound : i+n ≤ xs.size) :
    resident (writeBytes xs i f n) =
      (resident xs).extract 0 i ++ pack f n ++ (resident xs).extract (i+n) xs.size := by
  unfold resident
  rw [written xs f n bound]
  simp [prefix_,pack,Array.map_append,List.map_map,ByteArray.size]

def window (m : Memory) (start n : Nat) : ByteView := ⟨m.regions.size,start,n⟩
variable {m : Memory} {src : ByteView} {xs : ByteArray} {start n : Nat}

private theorem source (region : ByteRegion) (ok : region.valid m.regions) :
    (issued m xs).regions[region]! = m.regions[region]! := by
  cases region with
  | immutable _ => rfl
  | stored i =>
    change i < m.regions.size at ok
    change (m.regions.push xs)[i]! = m.regions[i]!
    rw [getElem!_pos _ _ (by simp; omega),getElem!_pos m.regions i ok,Array.getElem_push_lt ok]

private theorem target : (issued m xs).regions[(window m start n).region]! = xs := by
  change (m.regions.push xs)[m.regions.size]! = xs
  rw [getElem!_pos _ _ (by simp)];simp

theorem readable (back : Backed m src) : Backed (issued m xs) src := by
  refine ⟨?_,?_⟩
  · have old := back.region
    cases h : src.region <;> simp [h,issued,ByteRegion.valid] at old ⊢
    omega
  · rw [source _ back.region]; exact back.extent

theorem live (bound : start+n ≤ xs.size) : Backed (issued m xs) (window m start n) := by
  refine ⟨?_,?_⟩
  · change m.regions.size < (m.regions.push xs).size; simp
  · rw [target]; exact bound

theorem apart (back : Backed m src) : Separated src (window m start n) := by
  left
  intro eq
  have := back.region
  rw [eq] at this
  exact Nat.lt_irrefl _ this

private theorem replace (arr : Array α) (x y : α) : (arr.push x).set! arr.size y = arr.push y := by
  apply Array.toList_inj.mp
  simp [Array.set!_eq_setIfInBounds,List.set_append]

theorem copied (back : Backed m src) :
    copyField src (window m start n) (issued m xs) 0 n =
      issued m (writeBytes xs start (Bytes.byte m src) n) := by
  unfold copyField
  rw [source _ back.region,target]
  simp only [issued,window,ByteRegion.set,Nat.add_zero,replace]
  rfl
end Vive.Core.Reference.Library.ByteCopy.Loan
