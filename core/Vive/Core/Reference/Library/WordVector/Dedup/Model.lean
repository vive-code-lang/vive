-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Natural.Runs
import Vive.Core.Reference.Library.WordVector.Mutate

/-! The public effect is Lean’s List.eraseReps, which preserves the
    first word of each run of adjacent equals. The optimized provider
    starts moving words only at the first equal pair. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Dedup
open Adapter

abbrev Words := List UInt64

def squeeze (xs : Words) : Words := (VectorDedup.Natural.runs (· == ·) xs).kept

theorem spec_eq (xs : Words) : squeeze xs = xs.eraseReps := by
  simpa [squeeze] using VectorDedup.Natural.contents id (same := fun a b => a == b) (fun _ _ => rfl) xs

theorem bound (xs : Words) : (squeeze xs).length ≤ xs.length := by
  have all := (VectorDedup.Natural.accounted (· == ·) xs).length_eq
  unfold squeeze
  rw [List.length_append] at all
  omega

def result (v : Buffer) := {v with items := (squeeze v.items.toList).toArray}

theorem contents (v : Buffer) : (result v).items.toList = v.items.toList.eraseReps := spec_eq _
theorem valid (v : Buffer) (h : v.Valid) : (result v).Valid :=
  ⟨Nat.le_trans (bound _) h.bound,h.fits⟩

def spec (r : Request) := r.call .zero (some (result r.vec)) true 0 r.mem r.vec.len
abbrev Certificate (p : Checked) (proc : CheckedProc) := Mutation .zero spec p proc

end Dedup

end Vive.Core.Reference.Library.WordVector
