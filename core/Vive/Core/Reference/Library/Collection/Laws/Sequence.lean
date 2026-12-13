-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Laws.Model

/-! A successful subrange or split shares the original array and
    translates each endpoint by its starting offset. Reads return
    the selected resident exactly, with vacant results on refusal. -/
namespace Vive.Core.Reference.Library.Collection

namespace Sequence
open Laws
open Adapter (Diagram)

variable (s : Source) (r : Input)
abbrev loans (ans : Option Value) := ans.map (fun x => [Value.reference x])
theorem get_exact (args i) : (get s args i).spec r=observed r args 1 (loans (s.get r (index r i))) := by
  unfold get
  rw [read]
  cases h : s.get r (index r i) <;> simp [Diagram.eval,h,yes,no,loans]
theorem first_exact : (first s).spec r=observed r [root s] 1 (loans (s.get r 0)) := get_exact ..
theorem at_exact : (atIndex s).spec r =
    observed r [root s,bits pos] 1 (loans (s.get r (r.scalar "index").toNat)) := get_exact ..

variable {s r}
theorem missing (k : dense s) (big : s.len r ≤ i) : s.get r i=none := by
  have h := Laws.isSome (i:=i) r k
  cases e : s.get r i
  · rfl
  · simp [e,Nat.not_lt.mpr big] at h
theorem present (k : dense s) (lt : i < s.len r) : ∃ v, s.get r i=some v := by
  have h := Laws.isSome (i:=i) r k
  cases e : s.get r i
  · simp [e,lt] at h
  · exact ⟨_,rfl⟩

theorem predecessor (h : bounded s r) (nz : 0 < s.len r) :
    index r (Collection.length s-1)=s.len r-1 := by
  rw [Laws.sub r (by rw [atOne,atLength _ _ h]; omega),atOne,atLength _ _ h]
theorem last_exact (k : dense s) (h : bounded s r) :
    (last s).spec r=observed r [root s] 1 (loans (s.get r (s.len r-1))) := by
  unfold last
  rw [get_exact]
  by_cases nz : 0 < s.len r
  · rw [predecessor h nz]
  · rw [missing k (by omega),missing k (by omega)]

theorem initialized_exact (k : dense s) (src : Term) :
    (initialized s src).spec r = observed r [src] 1 (some [descriptor s r 0 (s.len r)]) := by
  unfold initialized
  rw [read, ← Laws.length r k]
  have eq : Store.slice (s.view r) = descriptor s r 0 (s.view r).size := by
    unfold descriptor Store.slice
    simp [Subarray.size, (s.view r).start_le_stop]
  rw [←eq]; rfl

theorem entire_exact (k : dense s) (h : bounded s r) (src : Term) :
    (entire s src).spec r = observed r [src] 1 (some [descriptor s r 0 (s.len r)]) := by
  unfold entire
  rw [read]
  simp [openAt,Diagram.eval,Laws.length r k,atLength _ _ h,yes]

theorem sub_exact (k : dense s) :
    (sub s).spec r = observed r [root s,bits low,bits high] 1
      (if index r low ≤ index r high ∧ index r high ≤ s.len r then some [descriptor s r (index r low) (index r high)] else none) := by
  unfold sub
  rw [read]
  by_cases le : index r low ≤ index r high
  · by_cases bound : index r high ≤ s.len r <;>
      simp [Diagram.eval,openAt,yes,no,Laws.length r k,Laws.sub _ le,le,bound,Nat.add_sub_of_le le]
  · simp [Diagram.eval,no,le]

theorem split_exact (k : dense s) (h : bounded s r) :
    (splitAt s).spec r = observed r [root s,bits mid] 2
      (if index r mid ≤ s.len r then
        some [descriptor s r 0 (index r mid),descriptor s r (index r mid) (s.len r)] else none) := by
  unfold splitAt
  rw [read]
  have n := atLength r s h
  by_cases cut : index r mid ≤ index r (Collection.length s)
  · have le : index r mid ≤ s.len r := n ▸ cut
    simp [Diagram.eval,openAt,yes,no,Laws.length r k,Laws.sub _ cut,n,le,Nat.add_sub_of_le le]
  · have le : ¬index r mid ≤ s.len r := n ▸ cut
    simp [Diagram.eval,no,n,le]

theorem splitFirst_exact (k : dense s) (h : bounded s r) :
    (splitFirst s).spec r = observed r [root s] 2
      ((s.get r 0).map fun v => [Value.reference v,descriptor s r 1 (s.len r)]) := by
  unfold splitFirst
  rw [read]
  by_cases nz : 0 < s.len r
  · obtain ⟨v,hit⟩ := present k nz
    have le : 1 ≤ s.len r := nz
    simp [Diagram.eval,openAt,yes,hit,Laws.length r k,predecessor h nz,Nat.add_sub_of_le le]
  · have hit : s.get r 0=none := missing k (by omega)
    simp [Diagram.eval,hit,no]

theorem splitLast_exact (k : dense s) (h : bounded s r) :
    (splitLast s).spec r = observed r [root s] 2
      ((s.get r (s.len r-1)).map fun v => [Value.reference v,descriptor s r 0 (s.len r-1)]) := by
  unfold splitLast
  rw [read]
  by_cases nz : 0 < s.len r
  · obtain ⟨v,hit⟩ := present k (show s.len r-1 < s.len r by omega)
    simp [Diagram.eval,openAt,yes,hit,Laws.length r k,atLength _ _ h,predecessor h nz,Nat.ne_of_gt nz]
  · have miss : s.get r (s.len r-1)=none := missing k (by omega)
    rw [miss]
    simp [Diagram.eval,atLength _ _ h,no,show s.len r=0 by omega]
end Sequence

end Vive.Core.Reference.Library.Collection
