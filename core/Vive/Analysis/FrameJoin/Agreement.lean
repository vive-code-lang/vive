-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.FrameJoin

namespace Vive.Analysis.FrameJoin

variable {α : Type} [BEq α] [LawfulBEq α]

/-- Retain only facts known on both edges. An incoming unknown slot
    can stay shared without even looking up the old fact. -/
@[inline] def agree (a b : Array (Option α)) :=
  zipWith (fun x y => if x == y then x else none)
    (fun old y => if y.isSome && old () != y then some none else none)
    (by intro x y; cases y <;> simp <;> split <;> simp_all) a b

theorem agree_right {a b : Array (Option α)} {i : Nat} {v : α}
    (known : (agree a b)[i]?.join = some v) : b[i]?.join = some v := by
  obtain ⟨u,w,_,atW,both⟩ := Array.getElem?_zipWith_eq_some.mp (Option.join_eq_some.mp known)
  split at both
  · rename_i same
    exact Option.join_eq_some.mpr (by rwa [← beq_iff_eq.mp same, both] at atW)
  · contradiction

end Vive.Analysis.FrameJoin
