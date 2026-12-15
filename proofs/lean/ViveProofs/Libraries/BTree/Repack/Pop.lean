-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Code

namespace ViveProofs.Libraries.BTree.Repack

open Vive.Core Reference Library IndexedSort

namespace Pop

def start (separator : Bool) := if separator then 28 else 16
def slot (separator : Bool) := if separator then 16 else 13

def before (x : Source) (i : Nat) (s : Bank) :=
  ((s.set 1 x.links.slot).set 4 (reg x.dense.toNat)).set 43 (reg (x.data.slot i+1))

def after (separator : Bool) (x : Source) (i : Nat) (s : Bank) :=
  ((((before x i s).set (slot separator) (reg (x.data.slot i))).set (slot separator+1) (reg x.dense.toNat)).set 43 (reg (previous x.data i)))

/-- The leaf loop and the separator both pop an original slot from
    the same chain. Neither case touches the payload arena. -/
theorem worker (g : Layout q) (separator : Bool) (x : Source) (s : Bank) (live : i < x.data.n)
    (more : At p pol q 44 (start separator+6) m (after separator x i s) P) :
    At p pol q 44 (start separator) m (before x i s) P := by
  have flag : x.dense.toNat < UInt64.size := by cases x.dense <;> decide
  have read := x.read i live
  let dst := slot separator+1
  cases separator <;>
    refine At.bin (g.down.site _) (dec (x.data.slot i)) rfl ?_ <;>
    refine At.write (g.down.site _) dst x.dense.toNat.toUInt64 rfl ?_ <;>
    refine At.lt (g.down.site _) (show 0 < UInt64.size by decide) flag rfl rfl ?_ ?_
  all_goals intro test
  all_goals first
    | have dense : x.dense := by cases eq : x.dense <;> simp [eq] at *
      rw [if_pos dense] at read
      refine At.write (g.down.site _) 43 (x.data.slot i).toUInt64 rfl ?_
      refine At.jump (g.down.site _) ?_
      unfold after at more
      rw [←read] at more
      exact more
    | have sparse : ¬x.dense := by cases eq : x.dense <;> simp [eq] at *
      rw [if_neg sparse] at read
      refine Resident.Stable.Indices.load (g.down.site _) x.links rfl rfl read.1 (x.data.slot_fit live) ?_
      rw [read.2]
      exact more

end Pop

end ViveProofs.Libraries.BTree.Repack
