-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Interval

namespace ViveProofs.Codes.Lookup

open Vive.Core Reference

variable (k : Kernel p q) {a : Input} {w : Interval} {dest : Ordering → Option UInt64}

theorem Kernel.complete (s : Locals) (fit : w.mid < UInt64.size) :
    Ends k a 74 (s.probing a w) k.tags.words[w.mid]? := by
  refine k.write (k.form.site 74) 42 w.mid.toUInt64 rfl ?_
  refine k.fetch k.tags (k.form.site 75) w.mid.toUInt64 rfl (fun _ => rfl) ?_
  rw [UInt64.toNat_ofNat_of_lt' fit]
  cases k.tags.words[w.mid]? with
  | none => exact k.refuse
  | some t => exact k.tag t

theorem Kernel.last (paths : Branches k a w dest) (i x : UInt64) (s : Locals) :
    Ends k a 67 ((s.cursor a w i).put 9 x) ((compareWords k.names.words i [x]).bind dest) := by
  refine k.write (k.form.site 67) 41 i rfl ?_
  refine k.fetch k.names (k.form.site 68) i rfl (fun _ => rfl) ?_
  rw [compareWords]
  cases k.names.words[i.toNat]? with
  | none => exact k.refuse
  | some y =>
    simp only [bind,Option.bind]
    refine k.write (k.form.site 69) 10 y rfl ?_
    refine k.branch (k.form.site 70) (x < y) rfl ?_ ?_
    · intro low
      rw [if_pos low]
      exact k.jump (k.form.site 71) (k.rebase paths.left rfl)
    intro low
    rw [if_neg low]
    refine k.branch (k.form.site 72) (y < x) rfl ?_ ?_
    · intro high
      rw [if_pos high]
      exact k.jump (k.form.site 73) (k.rebase paths.right rfl)
    intro high
    rw [if_neg high]
    exact k.rebase paths.done_ rfl

def Locals.accumulate (s : Locals) (a : Input) (w : Interval) (i : UInt64) (j : Nat) :=
  ((s.cursor a w i).put 9 (word (a.data.take j))).put 31 j.toUInt64

/-- The short loop folds exactly the bytes before its current index. -/
theorem Kernel.short (paths : Branches k a w dest) (i : UInt64) (j : Nat) (room : j ≤ a.len) (s : Locals) :
    Ends k a 44 (s.accumulate a w i j) ((compareWords k.names.words i [word a.data]).bind dest) := by
  refine k.natLt (k.form.site 44) (a.fit room) (right := a.len) a.sized rfl rfl ?_ ?_
  · intro more
    refine k.write (k.form.site 45) 30 j.toUInt64 rfl ?_
    refine k.write (k.form.site 46) 32 (word (a.data.take j) <<< 8) rfl ?_
    refine k.byte (k.form.site 47) j rfl more (fun _ => rfl) ?_
    refine k.write (k.form.site 48) 9 (word (a.data.take (j+1))) ?_ ?_
    · rw [a.push_next more]
      rfl
    refine k.write (k.form.site 49) 31 (j+1).toUInt64 ?_ ?_
    · rw [←add]
      rfl
    refine k.jump (k.form.site 50) ?_
    exact k.rebase (short paths i (j+1) (by omega)) rfl
  · intro exhausted
    have last : a.data.take j = a.data := List.take_of_length_le (by simpa using Nat.le_of_not_gt exhausted)
    have same : word (a.data.take j) = word a.data := congrArg word last
    rw [←same]
    exact k.jump (k.form.site 51) (k.rebase (k.last paths i _) rfl)
termination_by a.len-j

def Locals.reading (s : Locals) (a : Input) (w : Interval) (i : UInt64) (j : Nat) :=
  ((s.cursor a w i).put 34 j.toUInt64).put 35 (a.len-8).toUInt64

/-- At each long-key comparison, the code either chooses a search half or
    advances the table cursor and the position in the input window. -/
theorem Kernel.long (paths : Branches k a w dest) (fit : 8 ≤ a.len) (i : UInt64) (j : Nat)
    (room : j ≤ a.len) (s : Locals) :
    Ends k a 54 (s.reading a w i j) ((compareWords k.names.words i (a.blocks j)).bind dest) := by
  refine k.natLt (k.form.site 54) (a.fit room) (right := a.len-8) (a.fit (by omega)) rfl rfl ?_ ?_
  · intro before
    refine k.wide (k.form.site 55) j rfl (by omega) (fun _ => rfl) ?_
    refine k.write (k.form.site 56) 40 i rfl ?_
    refine k.fetch k.names (k.form.site 57) i rfl (fun _ => rfl) ?_
    rw [a.more before,compareWords]
    cases k.names.words[i.toNat]? with
    | none => exact k.refuse
    | some y =>
      simp only [bind,Option.bind]
      refine k.write (k.form.site 58) 10 y rfl ?_
      refine k.branch (k.form.site 59) (a.full j < y) rfl ?_ ?_
      · intro low
        rw [if_pos low]
        exact k.jump (k.form.site 60) (k.rebase paths.left rfl)
      intro low
      rw [if_neg low]
      refine k.branch (k.form.site 61) (y < a.full j) rfl ?_ ?_
      · intro high
        rw [if_pos high]
        exact k.jump (k.form.site 62) (k.rebase paths.right rfl)
      intro high
      rw [if_neg high]
      refine k.write (k.form.site 63) 28 (i+1) rfl ?_
      refine k.write (k.form.site 64) 34 (j+8).toUInt64 ?_ ?_
      · rw [←add]
        rfl
      refine k.jump (k.form.site 65) ?_
      exact k.rebase (long paths fit (i+1) (j+8) (by omega)) rfl
  · intro final_
    rw [a.finalBlock fit (Nat.le_of_not_gt final_)]
    refine k.wide (k.form.site 66) (a.len-8) rfl (by omega) (fun _ => rfl) ?_
    exact k.rebase (k.last paths i _) rfl
termination_by a.len-j

end ViveProofs.Codes.Lookup
