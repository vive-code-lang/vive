-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Model
import Vive.Core.Reference.Library.BufferRepeat.Resize.Reader
import Vive.Core.Reference.FrameOccupancy.Allocation

/-! Tagged resize forwards the target and word seed unchanged. The raw
    growth or truncation determines both the resident sequence and memory. -/
namespace Vive.Core.Reference.Library.WordVector.Resize
open Adapter BufferRepeat.Resize

abbrev Input := BufferRepeat.Fill.Request true
def resizeWord (e : Bool) : Input → Call := resize e
def spec (e : Bool) := Call.tagged ∘ resizeWord e

theorem resized (e : Bool) (r : Input) (yes : (resizeWord e r).ok) :
    ∃ cap xs, (resizeWord e r).out = args r cap xs ∧ cap < 2^64 ∧ r.stop.toNat ≤ cap ∧
      xs.size = r.stop.toNat ∧ xs.toList = r.live.toList.take r.stop.toNat ++ List.replicate (added r) r.value := by
  by_cases small : r.stop.toNat < r.live.size
  · let xs := Compaction.Truncate.kept r.live r.stop
    have z : added r = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt small)
    refine ⟨r.cap,xs,by simp [resizeWord,resize,small,xs],r.fit,Nat.le_trans (Nat.le_of_lt small) r.valid,?_,?_⟩
    · simp [xs,Compaction.Truncate.kept,Nat.min_eq_left (Nat.le_of_lt small)]
    · simp [xs,Compaction.Truncate.kept,z]
  · have grant : (ticket e r).1 := by simpa [resizeWord,resize,small,grow] using yes
    obtain ⟨_,enough,fit⟩ := bounds e r
    refine ⟨capacity e r,extended r,by simp [resizeWord,resize,small,grow,grant],fit,enough,?_,?_⟩
    · simp [extended,added];omega
    · have inside : r.live.toList.length ≤ r.stop.toNat := Nat.le_of_not_gt small
      simp [extended,List.take_of_length_le inside]

theorem refused (e : Bool) (r : Input) (no : (resizeWord e r).ok = false) :
    (resizeWord e r).out = input r ∧ (resizeWord e r).final.held = r.mem.held ∧ r.live.size < r.stop.toNat := by
  have small : ¬r.stop.toNat < r.live.size := by intro h;simp [resizeWord,resize,h] at no
  have grant : (ticket e r).1 = false := by simpa [resizeWord,resize,small,grow] using no
  have extra : r.cap < r.stop.toNat := by
    apply Classical.byContradiction
    intro h
    simp [ticket,capacity,Nat.le_of_not_gt h,Reference.request] at grant
  refine ⟨by simp [resizeWord,resize,small,grow,grant,input],?_,Nat.lt_of_le_of_lt r.valid extra⟩
  simp only [resizeWord,resize,if_neg small,grow]
  let t := ticket e r
  have charged := Ownership.requested (policy:=r.policy) (m:=r.mem)
    (n:=capacity e r-r.cap) (show _ = (t.1,t.2) from rfl)
  simpa [t,grant] using charged.2.1

theorem shrunk (e : Bool) (r : Input) (lt : r.stop.toNat ≤ r.live.size)
    (words : ∀ x ∈ r.live.toList, ∃ w, x = .word w) :
    (resizeWord e r).ok ∧ (resizeWord e r).out = args r r.cap (Compaction.Truncate.kept r.live r.stop) ∧
      (resizeWord e r).final = r.mem := by
  rcases Nat.lt_or_eq_of_le lt with small | same
  · simp only [resizeWord,resize,if_pos small]
    have inert : ∀ (tail : List Value), (∀ x ∈ tail, ∃ w, x = .word w) → Compaction.Truncate.discard r.mem tail = r.mem := by
      intro tail fit
      induction tail with
      | nil => rfl
      | cons x xs ih =>
        obtain ⟨w,rfl⟩ := fit x (by simp)
        change Compaction.Truncate.discard (release (.word w) r.mem) xs = r.mem
        rw [release]
        exact ih (fun y h => fit y (by simp [h]))
    exact ⟨trivial,trivial,inert _ (fun x h => words x (List.mem_of_mem_drop h))⟩
  · rw [resizeWord,sameSize e r same]
    simp [input,Compaction.Truncate.kept,same]

structure Certificate (p : Checked) (proc : CheckedProc) where
  shape : Shape proc false 2
  exactGrowth : Bool
  worker : Implementation (spec exactGrowth) p proc

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) :=
  if h : Shape q false 2 then
    let select (e : Bool) : Option (Certificate p q) := do
      let proof ← BufferRepeat.Resize.tagged? e p q
      return ⟨h,e,proof⟩
    select false <|> select true
  else none

end Vive.Core.Reference.Library.WordVector.Resize
