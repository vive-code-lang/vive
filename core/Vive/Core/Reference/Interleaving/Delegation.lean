-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Rights

namespace Vive.Core.Reference.Interleaving.Hosted

private theorem published {xs : List α} {pick : α → Nat} {put : α → Option Value} {s : Slots} {i : Nat}
    (set : (xs.foldl (fun row x => row.set! (pick x) (put x)) s)[i]! = some v) :
    s[i]! = some v ∨ ∃ x ∈ xs, pick x = i ∧ put x = some v := by
  induction xs generalizing s with
  | nil => exact .inl set
  | cons head tail ih =>
    rw [List.foldl_cons] at set
    rcases ih set with last | ⟨x,inside,valid⟩
    · by_cases targeted : pick head = i
      · rw [targeted] at last
        have room : i < s.size := by simpa using Ownership.inFrame last
        exact .inr ⟨head,.head _,targeted,by simpa [CallInventory.value_eq_join,room] using last⟩
      · exact .inl ((Slots.set_other targeted).symm.trans last)
    · exact .inr ⟨x,.tail _ inside,valid⟩

/-- A live slot after a call comes from the caller or a corresponding formal. -/
theorem restoredSource {i : Nat} {result : Slots} (prepared : prepareCall s xs ws = .ok (some (actual,parents)))
    (atSlot : (restoreArgs (moveArgs s xs) xs (restoreParents parents result))[i]! = some v) :
    s[i]! = some v ∨ ∃ j, (i,j) ∈ xs.zipIdx ∧ result[j]! = some v := by
  rcases published (pick := Prod.fst) (put := fun pair => (restoreParents parents result)[pair.2]!) atSlot
    with untouched | ⟨⟨a,j⟩,pair,rfl,written⟩
  · rw [moveArgs_value] at untouched
    split at untouched <;> first | contradiction | exact .inl untouched
  rcases published (pick := Prod.fst) (put := fun pair => some (.byteView pair.2)) written
    with child | ⟨⟨k,parent⟩,saved,rfl,value⟩
  · exact .inr ⟨j,pair,child⟩
  · exact .inl (((prepare_projection prepared pair).2 parent saved).symm.trans value)

/-- Existing formals restore their descriptors. A fresh editable result
    can bring back only authority already granted to the callee. -/
def Watch.returns (k : Watch rs) (q : CheckedProc) (input out : Slots) :=
  SameSlots q input out ∧ k.keeps q out

theorem Watch.receive {p : Checked} {k : Watch p.records} {pc : Nat}
    (ok : permissions p names) (here : Registered p names f)
    (site : f.code[pc]? = some (.step (.call name ts xs ws) y n)) (target : Machine.findProc p name = .ok child)
    (prepared : prepareCall s xs ws = .ok (some (actual,parents)))
    (prior : k.keeps f s) (same : SameSlots child actual out) (allow : child.decl.nativeLeaf.isNone → k.keeps child out) :
    k.returns f s (restoreArgs (moveArgs s xs) xs (restoreParents parents out)) := by
  have original (i : Nat) (held : Schedule.preserves p f.decl i (.step (.call name ts xs ws) y n)) :
      (restoreArgs (moveArgs s xs) xs (restoreParents parents out))[i]? = s[i]? := by
    apply rebind prepared
    intro j paired
    have forwards := List.all_eq_true.mp held (i,j) paired
    have seen := same j (by simpa [Checked.findProc?_eq,procedure target] using forwards)
    have bound := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp paired)).1
    have inside : j < actual.size := by rwa [prepare_size prepared]
    rw [getElem?_pos actual j inside] at seen
    exact ⟨(Array.getElem?_eq_some_iff.mp seen).1,by simp [CallInventory.value_eq_join,seen,inside]⟩
  refine ⟨fun i h => original i (site_kept (Bool.and_eq_true_iff.mp ok).1 here h site),?_⟩
  intro i v seen
  by_cases important : tracked f i
  rotate_left
  · simp [tracked,List.contains_iff_mem] at important
    simp [important.1,important.2]
  have held := (allowed (has_rights ok here) site).2 i important
  rcases Bool.or_eq_true_iff.mp held with originalSlot|mutable
  · rw [Slots.read_congr (original i originalSlot)] at seen
    exact prior i v seen
  simp only [Bool.and_eq_true,found target,Option.any_some,Bool.not_eq_true'] at mutable
  rcases restoredSource prepared seen with originalSlot|⟨j,pair,received⟩
  · exact prior i v originalSlot
  have edit : editable child.decl j := by simpa using List.all_eq_true.mp mutable.2.2 (i,j) pair
  have width := ((callRights ok here site target).1 (i,j) pair edit).2
  dsimp only at width
  exact ⟨fun _ => by rw [width]; exact (allow mutable.2.1 j v received).1 edit,fun no => by have := List.contains_iff_mem.mpr no; rw [mutable.1] at this; contradiction⟩

end Vive.Core.Reference.Interleaving.Hosted
