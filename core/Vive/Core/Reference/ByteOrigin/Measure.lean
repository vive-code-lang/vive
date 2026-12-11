-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Core.Reference.Interleaving.Layouts
import Vive.Core.IR.Program

namespace Vive.Core.Reference.ByteOrigin
open Interleaving

/-- The descriptor stores a count. For an object view the physical
    interval uses the declared object layout to turn that count into
    bytes. A count-only proof can also use the unscaled descriptor. -/
class Measure where
  physical : Bool

instance Measure.counts : Measure := ⟨false⟩
def Measure.bytes : Measure := ⟨true⟩

def stride [Measure] (p : Checked) (q : CheckedProc) (i : Nat) :=
  if Measure.physical then max 1 (Hosted.width p.records q.decl i) else 1

theorem positive [Measure] (p : Checked) (q : CheckedProc) (i : Nat) : 0 < stride p q i := by
  unfold stride; split <;> omega

/-- Normalize a descriptor's length while retaining its absolute
    offset and region. A byte descriptor is already normalized. -/
def extent (v : ByteView) (w : Nat) := if w = 1 then v else Objects.scale v w

theorem extent_scale (v : ByteView) (w : Nat) : extent v w = Objects.scale v w := by
  unfold extent; split <;> simp_all

@[simp] theorem extent_one (v : ByteView) : extent v 1 = v := rfl

def span [Measure] (p : Checked) (q : CheckedProc) (i : Nat) (v : ByteView) := extent v (stride p q i)

def ordinary [Measure] (arg : Slot) := !Measure.physical || !arg.ty.isTypedView

theorem stride_one [Measure] (normal : ordinary q.decl.slots[i]!) : stride p q i = 1 := by
  unfold stride
  split
  · rename_i counted
    unfold Hosted.width
    split
    · rename_i _ _ ty
      simp only [ordinary, ty, Ty.isTypedView, counted] at normal
      contradiction
    · rfl
  · rfl

theorem formalSlot {q : CheckedProc} {i : Nat} {s : Slot} (h : q.decl.args[i]? = some s) : q.decl.slots[i]! = s := by
  have bound := (List.getElem?_eq_some_iff.mp h).1
  simp [Proc.slots, List.getElem?_append_left bound, h]

def aligned [Measure] (p : Checked) (q child : CheckedProc) (ids : List Nat) :=
  Analysis.Indexed.all ids fun j i => stride p q i == stride p child j

theorem aligned_slot [Measure] (ok : aligned p q child ids) (at_ : ids[j]? = some i) :
    stride p q i = stride p child j :=
  beq_iff_eq.mp (List.all_eq_true.mp ok (i,j) (List.mem_zipIdx_iff_getElem?.mpr at_))

end Vive.Core.Reference.ByteOrigin
