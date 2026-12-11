-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Effects
import Vive.Core.Range.Restoration

/-! Patching an owner commutes with transferring its unique argument
    into a helper and restoring a returned formal on either return. -/
namespace Vive.Compiler.Optimization.OwnerDefaults
open Core Reference

namespace Patch
variable {args : List Nat} {i j k x : Nat} {s : Slots}

private theorem route (one : args.count i = 1) (at_ : args[j]? = some i) (h : args[k]? = some x) :
    x = i ↔ k = j := by
  constructor
  · intro e; subst x; exact Analysis.ListCounts.unique_position one h at_
  · intro e; subst k; exact Option.some.inj (h.symm.trans at_)

theorem moveArgs (d : Patch) (mem : i ∈ args) :
    Reference.moveArgs (d.slots i s) args = Reference.moveArgs s args := by
  induction args generalizing s with
  | nil => contradiction
  | cons k ks ih =>
    change Reference.moveArgs ((d.slots i s).set! k none) ks = Reference.moveArgs (s.set! k none) ks
    rcases List.mem_cons.mp mem with eq|more
    · rw [←eq,d.replace]
    · rw [show (d.slots i s).set! k none = d.slots i (s.set! k none) from Visibility.clear.symm,ih more]

theorem gather_slots (d : Patch) (one : args.count i = 1) (at_ : args[j]? = some i) :
    gatherArgs (d.slots i s) args = d.slots j (gatherArgs s args) := by
  apply Array.ext_getElem?
  intro k
  conv => rhs; rw [slots,Visibility.project,Array.getElem?_mapIdx]
  simp only [gatherArgs,List.getElem?_toArray,List.getElem?_map]
  cases h : args[k]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some,slot,route one at_ h]
    by_cases same : k = j
    · simp [(route one at_ h).mpr same,same]
    · simp [mt (route one at_ h).mp same,same]

private theorem initial (d : Patch) (i) (s) : initialView (d.slots i s) = initialView s := by
  by_cases same : d.slots i s = s
  · rw [same]
  obtain ⟨o,held⟩ := held same
  funext src
  cases src with
  | literal _ => rfl
  | input k =>
    by_cases same : k = i
    · subst k
      simp [initialView,slots,Visibility.project,held,edit,value]
    · rw [initialView,initialView,show (d.slots i s)[k]? = s[k]? from Visibility.get (by simp [same])]

theorem entered (d : Patch) (inside : j < s.size) :
    entrySlots proc (d.slots j s) = d.slots j (entrySlots proc s) := by
  let locals (xs : Slots) := proc.decl.locals.toArray.map (fun p => (p.byteSource.bind (initialView xs)).map Value.byteView)
  have eq : locals (d.slots j s) = locals s := by simp only [locals,initial]
  change d.slots j s ++ locals (d.slots j s) = d.slots j (s ++ locals s)
  rw [eq]
  apply Array.ext_getElem?
  intro k
  have size : (d.slots j s).size = s.size := Visibility.size
  by_cases left : k < s.size
  · rw [Array.getElem?_append_left (by rw [size]; exact left)]
    simp only [slots,Visibility.project,Array.getElem?_mapIdx,Array.getElem?_append_left left]
  · have right : s.size ≤ k := by omega
    rw [Array.getElem?_append_right (by rw [size]; exact right),size]
    rw [show (d.slots j (s ++ locals s))[k]? = (s ++ locals s)[k]? from Visibility.get (by simp; omega)]
    rw [Array.getElem?_append_right right]

private theorem byteView (d : Patch) (s : Slots) (i k : Nat) :
    readByteView (d.slots i s) k = readByteView s k := by
  by_cases hit : k = i
  · subst k
    by_cases eq : d.slots i s = s
    · rw [eq]
    obtain ⟨_,held⟩ := held eq
    obtain ⟨a,b⟩ := live held
    simp only [readByteView,a,b]
    rfl
  · rw [readByteView,readByteView,show liveAt (d.slots i s) k = liveAt s k from Visibility.live (by simp [hit])]

private theorem narrow (d : Patch) (i : Nat) (s : Slots) (k : Nat) (v : ByteView) :
    (d.slots i s).set! k (some (.byteView v)) = d.slots i (s.set! k (some (.byteView v))) := by
  symm
  by_cases h : k = i
  · exact Visibility.hidden_write (by simp [h])
  · exact Visibility.write (by simp [h])

theorem prepare (d : Patch) (one : args.count i = 1) (at_ : args[j]? = some i) :
    prepareCall (d.slots i s) args ws =
      (prepareCall s args ws).map (Option.map (fun (vs,parents) => (d.slots j vs,parents))) := by
  apply prepare_map _ (d.gather_slots one at_) (narrow d j) (fun _ _ => (byteView d s i _).symm)
  apply List.map_congr_left
  intro w _
  simp only [windowRead,Patch.readArg]

theorem parents (d : Patch) (ps : List (Nat × ByteView)) :
    restoreParents ps (d.slots i s) = d.slots i (restoreParents ps s) := by
  induction ps generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change restoreParents xs ((d.slots i s).set! x.1 (some (.byteView x.2))) =
      d.slots i (restoreParents xs (s.set! x.1 (some (.byteView x.2))))
    rw [narrow,ih]

variable {out : Slots}

/-- The patch reaches its actual precisely when no later formal overwrites it. -/
theorem restore (d : Patch) (pos : args[j]? = some i) :
    Reference.restoreArgs s args (d.slots j out) =
      if i ∉ args.drop (j+1) then d.slots i (Reference.restoreArgs s args out)
      else Reference.restoreArgs s args out := by
  have used := List.mem_of_getElem? pos
  split
  · rename_i final_
    have last : Analysis.ListCounts.Last args i j := ⟨pos,final_⟩
    apply Range.restore_eq (by simp [slots,Visibility.size,restoreArgs_size])
    · intro k _ away
      have diff : k ≠ i := fun eq => away (eq.symm ▸ used)
      rw [slots,Visibility.get (by simp [diff]),Range.restore_unpassed _ _ _ _ away]
    intro k p room received
    have inside : k < s.size := by simpa [slots,Visibility.size,restoreArgs_size] using room
    have same : p = j ↔ k = i := by
      constructor
      · rintro rfl; exact Option.some.inj (received.1.symm.trans pos)
      · rintro rfl; exact received.unique last
    rw [slot,slots,Visibility.project,Array.getElem?_mapIdx,Range.restore_at received inside]
    by_cases hit : k = i <;> simp [same,hit]
  · rename_i later
    apply Range.restore_eq (by rw [restoreArgs_size])
    · intro k _ away
      rw [Range.restore_unpassed _ _ _ _ away]
    intro k p room last
    have diff : p ≠ j := by
      rintro rfl
      cases Option.some.inj (last.1.symm.trans pos)
      exact later last.2
    rw [slot,if_neg diff,Range.restore_at last (by rwa [restoreArgs_size] at room)]

theorem restoreArgs (d : Patch) (pos : args[j]? = some i) (ok : d.SafeAt g ⟨name,pc,i,cs⟩) :
    Changes g name pc cs (Reference.restoreArgs s args out) (Reference.restoreArgs s args (d.slots j out)) := by
  rw [d.restore pos]
  split
  · exact .patch ok
  · exact .same

end Patch

end Vive.Compiler.Optimization.OwnerDefaults
