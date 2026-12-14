-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Resize.Reader
import Vive.Core.Reference.FrameOccupancy.Allocation

/-! Tagged resize forwards the target and copied seed unchanged. The raw
    growth or truncation determines both the resident sequence and memory. -/
namespace Vive.Core.Reference.Library.WordVector.Resize
open Adapter BufferRepeat.Resize
open Collection.Dense.Edit (Format)

def spec (w e : Bool) (f : Format) := f.returned (flow:=.status) ∘ resize (w:=w) e

variable {w : Bool}

theorem resized (e : Bool) (r : BufferRepeat.Fill.Request w) (yes : (resize e r).ok) :
    ∃ cap xs, (resize e r).out = args r cap xs ∧ cap < 2^64 ∧ r.stop.toNat ≤ cap ∧
      xs.size = r.stop.toNat ∧ xs.toList = r.live.toList.take r.stop.toNat ++ List.replicate (added r) r.value := by
  by_cases small : r.stop.toNat < r.live.size
  · let xs := Compaction.Truncate.kept r.live r.stop
    have z : added r = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt small)
    refine ⟨r.cap,xs,by simp [resize,small,xs],r.fit,Nat.le_trans (Nat.le_of_lt small) r.valid,?_,?_⟩
    · simp [xs,Compaction.Truncate.kept,Nat.min_eq_left (Nat.le_of_lt small)]
    · simp [xs,Compaction.Truncate.kept,z]
  · have grant : (ticket e r).1 := by simpa [resize,small,grow] using yes
    obtain ⟨_,enough,fit⟩ := bounds e r
    refine ⟨capacity e r,extended r,by simp [resize,small,grow,grant],fit,enough,?_,?_⟩
    · simp [extended,added];omega
    · have inside : r.live.toList.length ≤ r.stop.toNat := Nat.le_of_not_gt small
      simp [extended,List.take_of_length_le inside]

theorem refused (e : Bool) (r : BufferRepeat.Fill.Request w) (no : (resize e r).ok = false) :
    (resize e r).out = input r ∧ (resize e r).final.held = r.mem.held ∧ r.live.size < r.stop.toNat := by
  have small : ¬r.stop.toNat < r.live.size := by intro h;simp [resize,h] at no
  have grant : (ticket e r).1 = false := by simpa [resize,small,grow] using no
  have extra : r.cap < r.stop.toNat := by
    apply Classical.byContradiction
    intro h
    simp [ticket,capacity,Nat.le_of_not_gt h,Reference.request] at grant
  refine ⟨by simp [resize,small,grow,grant,input],?_,Nat.lt_of_le_of_lt r.valid extra⟩
  simp only [resize,if_neg small,grow]
  let t := ticket e r
  have charged := Ownership.requested (policy:=r.policy) (m:=r.mem)
    (n:=capacity e r-r.cap) (show _ = (t.1,t.2) from rfl)
  simpa [t,grant] using charged.2.1

theorem shrunk (e : Bool) (r : BufferRepeat.Fill.Request w) (lt : r.stop.toNat ≤ r.live.size)
    (words : ∀ x ∈ r.live.toList, ∃ w, x = .word w) :
    (resize e r).ok ∧ (resize e r).out = args r r.cap (Compaction.Truncate.kept r.live r.stop) ∧
      (resize e r).final = r.mem := by
  rcases Nat.lt_or_eq_of_le lt with small | same
  · simp only [resize,if_pos small]
    exact ⟨trivial,trivial,Compaction.Truncate.discard_words r.mem _ (fun x h => words x (List.mem_of_mem_drop h))⟩
  · rw [sameSize e r same]
    simp [input,Compaction.Truncate.kept,same]

def signature (q : CheckedProc) : List Collection.Dense.Edit.ReplyKind :=
  match Collection.Dense.Edit.receiver? q 1 with
  | some (t,(item,true)::out) => if t == item then Collection.Dense.Edit.replies (t == .word) out else []
  | _ => []

structure Certificate (p : Checked) (proc : CheckedProc) where
  form : Collection.Dense.Edit.ReplyKind
  shape : form ∈ signature proc
  exactGrowth : Bool
  worker : Implementation (spec form.scalar exactGrowth form.format) p proc

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) :=
  (signature q).attach.findSome? fun ⟨form,h⟩ =>
    [false,true].findSome? fun e =>
      (BufferRepeat.Resize.tagged? form.scalar e form.format p q).map (Certificate.mk form h e)

end Vive.Core.Reference.Library.WordVector.Resize
