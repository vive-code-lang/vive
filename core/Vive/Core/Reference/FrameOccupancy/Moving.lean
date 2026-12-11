-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.CallCustody
import Vive.Core.Reference.FrameOccupancy.Inventory

namespace Vive.Core.Reference.Ownership
open FrameOccupancy.Composition

theorem move_at (s : Slots) (ids : List Nat) (i : Nat) :
    (moveArgs s ids)[i]! = if i ∈ ids then none else s[i]! := by
  simp only [CallInventory.value_eq_join,CallCustody.saved_slot]

theorem set_other (s : Slots) (v : Option Value) (apart : i ≠ j) :
    (s.set! i v)[j]! = s[j]! := by
  simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,apart]

namespace Asset

theorem moveShared (a : Asset) (s : Slots)
    (distinct : ids.Pairwise fun i j => i ≠ j ∨ a.slot s[i]! = 0)
    (inside : ∀ i ∈ ids, i < s.size) :
    a.frame (moveArgs s ids) + weight (fun i => a.slot s[i]!) ids = a.frame s := by
  induction ids generalizing s with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨apart,distinct⟩ := List.pairwise_cons.mp distinct
    have one := a.set s (inside i (.head _)) .none
    have retained (j : Nat) (hit : j ∈ xs) : a.slot (s.set! i .none)[j]! = a.slot s[j]! := by
      by_cases h : i = j
      · subst j
        have none := (apart i hit).resolve_left (by simp)
        rw [none,CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
        simp only [↓reduceIte]; split <;> rfl
      · rw [set_other _ _ h]
    have rest := ih (s.set! i .none) (by
      apply distinct.imp_of_mem
      intro x y hit _ h
      rw [retained x hit]; exact h) (by
      intro j hj; simpa [Array.set!_eq_setIfInBounds] using inside j (.tail _ hj))
    have same := List.map_congr_left retained
    change a.frame (moveArgs (s.set! i .none) xs) + _ = _
    simp only [weight.cons,none,Nat.add_zero] at one ⊢
    simp only [weight,same] at rest ⊢
    omega

theorem move (a : Asset) (s : Slots) (distinct : ids.Nodup) (inside : ∀ i ∈ ids, i < s.size) :
    a.frame (moveArgs s ids) + weight (fun i => a.slot s[i]!) ids = a.frame s :=
  a.moveShared s (List.Pairwise.imp Or.inl distinct) inside

theorem gather (a : Asset) (read : ids.mapM (liveAt s) = .ok vs) :
    (∀ i ∈ ids, i < s.size) ∧ weight a.value vs = weight (fun i => a.slot s[i]!) ids := by
  induction ids generalizing vs with
  | nil => cases read; simp
  | cons i xs ih =>
    rw [List.mapM_cons] at read
    obtain ⟨v,live,next⟩ := Result.bind_ok read
    obtain ⟨rest,left,done⟩ := Result.bind_ok next
    cases done
    obtain ⟨room,extent⟩ := ih left
    have here := source_slot live
    exact ⟨by simp [inFrame here]; exact room,by simp [here,extent]⟩

theorem pack (a : Asset) (read : ids.mapM (liveAt s) = .ok vs) (distinct : ids.Nodup)
    (room : dst < s.size) (spare : a.slot s[dst]! = 0) (bound : a.value v = weight a.value vs) :
    a.frame ((moveArgs s ids).set! dst (.some v)) = a.frame s := by
  obtain ⟨inside,weight⟩ := a.gather read
  have old := a.move s distinct inside
  have put := a.set (moveArgs s ids) (i := dst) (by simpa [moveArgs_size] using room) (.some v)
  simp only [some,bound,move_at,apply_ite a.slot,none,spare,ite_self,Nat.add_zero] at put
  omega

def publish (s : Slots) (writes : List (Nat × Option Value)) :=
  writes.foldl (fun xs (i,v) => xs.set! i v) s

theorem installShared (a : Asset) (s : Slots) (writes : List (Nat × Option Value))
    (distinct : writes.Pairwise fun p q => p.1 ≠ q.1 ∨ a.slot p.2 = 0)
    (empty : ∀ i ∈ writes.map Prod.fst, i < s.size ∧ a.slot s[i]! = 0) :
    a.frame (publish s writes) = a.frame s + weight a.slot (writes.map Prod.snd) := by
  induction writes generalizing s with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨i,v⟩ := pair
    obtain ⟨apart,restOK⟩ := List.pairwise_cons.mp distinct
    obtain ⟨bound,spare⟩ := empty i (.head _)
    have one := a.set s bound v
    have all := ih (s.set! i v) restOK (by
      intro j hj
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
      by_cases h : i = q.fst
      · rw [← h]
        have zero := (apart q hq).resolve_left (by simp [h])
        simpa [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,bound] using zero
      · rw [set_other _ _ h]
        simpa [Array.set!_eq_setIfInBounds] using empty _ (.tail _ (List.mem_map_of_mem hq)))
    change a.frame (publish (s.set! i v) rest) = _
    simp only [List.map_cons,weight.cons] at all ⊢
    omega

theorem install (a : Asset) (s : Slots) (writes : List (Nat × Option Value))
    (distinct : (writes.map Prod.fst).Nodup)
    (empty : ∀ i ∈ writes.map Prod.fst, i < s.size ∧ a.slot s[i]! = 0) :
    a.frame (publish s writes) = a.frame s + weight a.slot (writes.map Prod.snd) :=
  a.installShared s writes (List.Pairwise.imp Or.inl (List.pairwise_map.mp distinct)) empty

theorem unpack (a : Asset) (held : s[src]! = .some v) (bound : a.value v = weight a.value vs)
    (distinct : (src::ids).Nodup) (width : ids.length = vs.length)
    (spare : ∀ i ∈ ids, i < s.size ∧ a.slot s[i]! = 0) :
    a.frame ((ids.zip vs).foldl (fun (s : Slots) (i,v) => s.set! i (.some v)) (s.set! src .none)) = a.frame s := by
  let writes := (ids.zip vs).map fun (i,v) => (i,Option.some v)
  have dest : writes.map Prod.fst = ids := by simp [writes,List.map_map,Function.comp_def,List.map_fst_zip,width]
  have cost : weight a.slot (writes.map Prod.snd) = weight a.value vs := by
    rw [← List.map_snd_zip (l₁ := ids) (l₂ := vs) (by omega)]
    simp [writes,weight,List.map_map,Function.comp_def]
  obtain ⟨apart,unique⟩ := List.nodup_cons.mp distinct
  have clear := a.set s (inFrame held) .none
  have ready := a.install (s.set! src .none) writes (dest.symm ▸ unique) (by
    rw [dest]
    intro i hi
    rw [set_other _ _ (show src ≠ i from fun eq => apart (eq.symm ▸ hi))]
    simpa [Array.set!_eq_setIfInBounds] using spare i hi)
  simp only [held,some,none,bound,Nat.add_zero] at clear
  rw [cost,clear] at ready
  simpa only [publish,writes,List.foldl_map] using ready

theorem views (a : Asset) (s : Slots) (parents : List (Nat × ByteView))
    (free : ∀ i ∈ parents.map Prod.fst, a.slot s[i]! = 0) :
    a.frame (restoreParents parents s) = a.frame s ∧
      ∀ i : Nat, a.slot (restoreParents parents s)[i]! = a.slot s[i]! := by
  induction parents generalizing s with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons p rest ih =>
    obtain ⟨i,view⟩ := p
    have clear := free i (.head _)
    let value := Option.some (Value.byteView view)
    have same (j : Nat) : a.slot (s.set! i value)[j]! = a.slot s[j]! := by
      by_cases diff : i ≠ j
      · rw [set_other _ _ diff]
      have : i = j := by omega
      subst j
      rw [clear,CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
      simp only [↓reduceIte]; split <;> simp [value]
    obtain ⟨whole,each⟩ := ih (s.set! i value) (fun j hit => (same j).trans (free j (.tail _ hit)))
    exact ⟨whole.trans (a.replace (by simp [value,clear])),fun j => (each j).trans (same j)⟩

theorem entry (a : Asset) (proc : CheckedProc) (args : Slots) :
    a.frame (entrySlots proc args) = a.frame args := by
  unfold entrySlots frame
  rw [Array.toList_append,weight.append]
  suffices weight a.slot (proc.decl.locals.toArray.map (fun s =>
      (s.byteSource.bind (initialView args)).map Value.byteView)).toList = 0 by exact congrArg (fun n => weight a.slot args.toList + n) this
  apply weight.zero
  intro x mem
  obtain ⟨s,_,rfl⟩ := Array.mem_map.mp (Array.mem_toList.mp mem)
  cases s.byteSource.bind (initialView args) <;> simp

theorem gathered (a : Asset) (s : Slots) (ids : List Nat) :
    a.frame ((ids.map fun i => s[i]!).toArray) = weight (fun i => a.slot s[i]!) ids := by
  simp [frame,weight,List.map_map,Function.comp_def]

private theorem range_le (f : Nat → Nat) (n k : Nat) (le : n ≤ k) (endAt : ∀ i, n ≤ i → f i = 0) :
    weight f (List.range k) = weight f (List.range n) := by
  induction k with
  | zero => have : n = 0 := by omega
            rw [this]
  | succ k ih =>
    by_cases endNow : n = k+1
    · rw [endNow]
    simp only [List.range_succ,weight.append,weight.cons,weight.nil,endAt k (by omega),Nat.add_zero]
    exact ih (by omega)

private theorem prefixSize (a : Asset) (s : Slots) (endAt : ∀ i, n ≤ i → a.slot s[i]! = 0) :
    weight (fun i => a.slot s[i]!) (List.range n) = a.frame s := by
  have all : weight (fun i => a.slot s[i]!) (List.range s.size) = a.frame s := by
    unfold frame weight
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h _
      simp only [List.getElem_map,List.getElem_range,Array.getElem_toList]
      rw [getElem!_pos s i (by simpa using h)]
  rw [← all]
  by_cases short : n ≤ s.size
  · exact (range_le _ _ _ short endAt).symm
  · exact range_le _ _ _ (by omega) (by
      intro i outside
      rw [getElem!_neg s i (by omega)]; rfl)

theorem restoreShared (a : Asset) (s : Slots) (ids : List Nat) (returned : Slots)
    (distinct : ids.zipIdx.Pairwise fun p q => p.1 ≠ q.1 ∨ a.slot returned[p.2]! = 0) (inside : ∀ i ∈ ids, i < s.size)
    (free : ∀ i, ids.length ≤ i → a.slot returned[i]! = 0) :
    a.frame (restoreArgs (moveArgs s ids) ids returned) = a.frame (moveArgs s ids) + a.frame returned := by
  let writes := ids.zipIdx.map fun (i,j) => (i,returned[j]!)
  have dest : writes.map Prod.fst = ids := by simp [writes,List.map_map,Function.comp_def,List.zipIdx_map_fst]
  have payload : writes.map Prod.snd = (List.range ids.length).map (fun j => returned[j]!) := by
    apply List.ext_getElem
    · simp [writes]
    · intro i hi hj
      simp [writes]
  have updated := a.installShared (moveArgs s ids) writes (List.pairwise_map.mpr distinct) (by
    rw [dest]
    exact fun i hi => ⟨by simpa [moveArgs_size] using inside i hi,by simp [move_at,hi]⟩)
  rw [payload] at updated
  rw [← prefixSize a returned free]
  simpa only [publish,restoreArgs,writes,List.foldl_map,weight,List.map_map,Function.comp_def] using updated

theorem restore (a : Asset) (s : Slots) (ids : List Nat) (returned : Slots)
    (distinct : ids.Nodup) (inside : ∀ i ∈ ids, i < s.size)
    (free : ∀ i, ids.length ≤ i → a.slot returned[i]! = 0) :
    a.frame (restoreArgs (moveArgs s ids) ids returned) = a.frame (moveArgs s ids) + a.frame returned := by
  have separate : (ids.zipIdx.map Prod.fst).Nodup := by simpa using distinct
  exact a.restoreShared s ids returned (List.Pairwise.imp Or.inl (List.pairwise_map.mp separate)) inside free

end Asset
end Vive.Core.Reference.Ownership
