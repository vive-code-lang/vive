-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Series

/-! An interval of generated rows without fragment calls survives
    the second pass. Its final position counts the leaves produced
    by exactly the roots preceding the interval. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow)
namespace Fragment

def Quiet (rs : List ExpandedRow) := ∀ x ∈ rs, ¬Requested x

instance : Decidable (Quiet rs) := by unfold Quiet Requested; simp only [←invokes_iff]; infer_instance

theorem Series.unchanged (h : Series path fs mask k rs ts) (quiet : Quiet rs) : leaves ts = rs := by
  induction h with
  | nil => simp [leaves]
  | next root _ ih =>
    obtain ⟨no,rest⟩ := List.forall_mem_cons.mp quiet
    cases root with
    | leaf => simp [leaves,ih rest]
    | branch _ ready => exact (no ready.1.requested).elim

theorem Series.take (h : Series path fs mask k rs ts) (n : Nat) :
    Series path fs mask k (rs.take n) (ts.take n) := by
  induction h generalizing n with
  | nil => simp; exact .nil
  | next root _ ih =>
    cases n with
    | zero => exact .nil
    | succ n => exact .next root (ih n)

theorem Series.drop (h : Series path fs mask k rs ts) (n : Nat) :
    Series path fs mask (k+n) (rs.drop n) (ts.drop n) := by
  induction h generalizing n with
  | nil => simp; exact .nil
  | next root more ih =>
    cases n with
    | zero => exact .next root more
    | succ n => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih n

private theorem split (ts : List Tree) (n : Nat) : leaves ts = leaves (ts.take n) ++ leaves (ts.drop n) := by
  rw [←leaves_append,List.take_append_drop]

theorem Series.retained (h : Series path fs mask k rs ts) (quiet : Quiet ((rs.drop pos).take n)) :
    leaves ts = leaves (ts.take pos) ++ ((rs.drop pos).take n ++ leaves (ts.drop (pos+n))) := by
  rw [split ts pos,split (ts.drop pos) n,((h.drop pos).take n).unchanged quiet,List.drop_drop]

end Fragment

end ViveProofs.Parser.Family
