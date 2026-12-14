-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Layout
import Vive.Core.Typing.Objects

namespace Vive.Core.Reference.ObjectCodec
/-- Inspect the finite descriptor, even for a nominal source type. -/
def every (test : Ty → Bool) : ObjectShape → Bool
  | .scalar t => test t
  | .array _ e => every test e
  | .product _ fs => fs.attach.all fun x => every test x.val
termination_by shape => sizeOf shape
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem x.property
    simp; omega

def concrete := every Ty.isScalar

theorem concrete_of_plain {s : ObjectShape} (plain : s.plain) : concrete s := by
  unfold concrete
  rw [every.eq_def]
  rw [ObjectShape.plain.eq_def] at plain
  cases s with
  | scalar t => cases t <;> simp [ObjectShape.bytePlain] at plain <;> rfl
  | array => exact concrete_of_plain plain
  | product =>
    apply List.all_eq_true.mpr
    intro child hit
    exact concrete_of_plain (List.all_eq_true.mp plain child hit)
termination_by sizeOf s
decreasing_by
  · simp_all; omega
  · have := List.sizeOf_lt_of_mem child.property
    simp_all; omega

/-- These scalar types admit every bit pattern of their runtime
    carrier. Narrow signed words require canonical sign extension. -/
def full : Ty → Bool
  | .word | .octet | .fp _ => true
  | .integer i =>
    let d := i.storage
    d == .octet || (decide (d.rep.width = .u64) && d.unrestricted)
  | _ => false

end Vive.Core.Reference.ObjectCodec
