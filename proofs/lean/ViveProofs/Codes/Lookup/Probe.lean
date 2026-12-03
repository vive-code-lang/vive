-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Compare

namespace ViveProofs.Codes.Lookup

open Vive.Core Reference

variable (k : Kernel p q) {a : Input} {w : Interval} {dest : Ordering → Option UInt64}

private theorem Kernel.spelling (paths : Branches k a w dest) (filled : 0 < a.len)
    (i : UInt64) (s : Locals) :
    Ends k a 40 (s.cursor a w i) ((compareWords k.names.words i (pieces a.data)).bind dest) := by
  refine k.natLt (k.form.site 40) (left := a.len) (right := 8) a.sized (by decide) rfl rfl ?_ ?_
  · intro short_
    have small : a.data.length ≤ 8 := by simpa using Nat.le_of_lt short_
    have pos : a.data.length ≠ 0 := by simpa using Nat.ne_of_gt filled
    rw [pieces,if_neg pos,if_pos small]
    refine k.write (k.form.site 41) 9 0 rfl ?_
    refine k.write (k.form.site 42) 29 a.n rfl ?_
    refine k.write (k.form.site 43) 31 0 rfl ?_
    exact k.rebase (k.short paths i 0 (by omega)) rfl
  · intro long_
    have fit := Nat.le_of_not_gt long_
    have body : a.blocks 0 = pieces a.data := by simp [Input.blocks]
    rw [←body]
    refine k.write (k.form.site 52) 34 0 rfl ?_
    refine k.write (k.form.site 53) 35 (a.len-8).toUInt64 ?_ ?_
    · rw [←Library.word_sub fit]
      rfl
    exact k.rebase (k.long paths fit i 0 (by omega)) rfl

private def Locals.sizedRow (s : Locals) (a : Input) (w : Interval) (start : UInt64) (n : Nat) :=
  ((s.probing a w).put 7 start).put 8 n.toUInt64

private theorem Kernel.compareRow (paths : Branches k a w dest) (filled : 0 < a.len)
    (start : UInt64) (n : Nat) (fit : n < UInt64.size) (s : Locals) :
    Ends k a 35 (s.sizedRow a w start n)
      ((if a.len < n then some .lt else if n < a.len then some .gt
        else compareWords k.names.words (start >>> 3) (pieces a.data)).bind dest) := by
  refine k.natLt (k.form.site 35) (left := a.len) a.sized fit rfl rfl ?_ ?_
  · intro low
    rw [if_pos low]
    exact k.jump (k.form.site 36) (k.rebase paths.left rfl)
  intro low
  rw [if_neg low]
  refine k.natLt (k.form.site 37) (right := a.len) fit a.sized rfl rfl ?_ ?_
  · intro high
    rw [if_pos high]
    exact k.jump (k.form.site 38) (k.rebase paths.right rfl)
  intro high
  rw [if_neg high]
  refine k.write (k.form.site 39) 28 (start >>> 3) rfl ?_
  exact k.rebase (k.spelling paths filled _) rfl

/-- The two offset calls determine a candidate's length and its first
    word in the packed names table. An invalid offset index refuses. -/
theorem Kernel.examines (paths : Branches k a w dest) (filled : 0 < a.len)
    (fit : w.mid+1 < UInt64.size) (s : Locals) :
    Ends k a 25 (s.probing a w) ((probe k.image a.data w.mid).bind dest) := by
  refine k.write (k.form.site 25) 38 w.mid.toUInt64 rfl ?_
  refine k.fetch k.offsets (k.form.site 26) w.mid.toUInt64 rfl (fun _ => rfl) ?_
  rw [UInt64.toNat_ofNat_of_lt' (by omega : w.mid < UInt64.size)]
  unfold probe region Layout.image
  cases k.offsets.words[w.mid]? with
  | none => exact k.refuse
  | some before =>
    let start := (before+7) &&& 0xfffffffffffffff8
    refine k.write (k.form.site 27) 24 before rfl ?_
    refine k.write (k.form.site 28) 25 (before+7) rfl ?_
    refine k.write (k.form.site 29) 7 start rfl ?_
    refine k.write (k.form.site 30) 27 (w.mid+1).toUInt64 ?_ ?_
    · rw [←add]
      rfl
    refine k.write (k.form.site 31) 39 (w.mid+1).toUInt64 rfl ?_
    refine k.fetch k.offsets (k.form.site 32) (w.mid+1).toUInt64 rfl (fun _ => rfl) ?_
    rw [UInt64.toNat_ofNat_of_lt' fit]
    cases k.offsets.words[w.mid+1]? with
    | none => exact k.refuse
    | some after =>
      let count := after - start
      refine k.write (k.form.site 33) 26 after rfl ?_
      refine k.write (k.form.site 34) 8 count.toNat.toUInt64 ?_ ?_
      · rw [show count.toNat.toUInt64 = count by simp]
        rfl
      have n : a.data.length = a.len := contents_length
      rw [n]
      exact k.rebase (k.compareRow paths filled start count.toNat count.toNat_lt) rfl

end ViveProofs.Codes.Lookup
