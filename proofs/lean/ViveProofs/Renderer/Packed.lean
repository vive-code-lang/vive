-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lanes
import Vive.C.Word
import ViveProofs.Renderer.WordHelpers
import ViveProofs.Renderer.Packed.Helper

/-! The result of every packed call in a selected worker. -/
namespace ViveProofs.Renderer.Packed
open Vive.C.Scalar.Packed (execute)
open Vive.Core.IR (LaneOp LaneWidth)
open Vive.Core.Native
variable {name : String} {op : LaneOp} {w : LaneWidth}

theorem read_name (op : LaneOp) (w : LaneWidth) (n : String) :
    Vive.C.Scalar.Packed.parse? (Vive.C.laneName n op w) = some (op,w) := by
  have eq := (LaneOp.parse?_iff op.spelling op).mpr rfl
  have chars : (Vive.C.laneName n op w).toList = n.toList ++ ("lane_" ++ op.name ++ "_" ++ toString w.bits).toList := by
    change ([] ++ n.data ++ "lane_".data ++ op.name.data ++ "_".data ++ (toString w.bits).data ++ []) = n.data ++ ("lane_".data ++ op.name.data ++ "_".data ++ (toString w.bits).data)
    simp [List.append_assoc]
  unfold Vive.C.Scalar.Packed.parse?
  rw [chars,List.reverse_append]
  have body : (do
      let fn ← LaneOp.parse? op.spelling
      return (fn,w)) = some (op,w) := by rw [eq]; rfl
  cases op <;> cases w <;> exact body

abbrev Uses (text name : String) (op : LaneOp) (w : LaneWidth) := WordHelpers.Uses text name (.packed op w)

def Implements (text name : String) (op : LaneOp) (w : LaneWidth) :=
  ∀ (vector : Bool) (a b : UInt64),
    execute vector name w text a b = some (num (Arithmetic.Packed.meaning op w a.toNat b.toNat))

theorem image (img : ScalarC.Image p root sym u family) (site : Uses img.definition.text name op w) :
    ∃ text ∈ u.declarations, Implements text name op w := by
  obtain ⟨text,mem,fn⟩ := WordHelpers.image img site
  exact ⟨text,mem,meaning fn⟩

theorem group (g : ScalarC.Group.Image p root sym u notes extra) (selected : f ∈ g.members)
    (site : Uses f.definition.text name op w) : ∃ text ∈ u.declarations, Implements text name op w := by
  obtain ⟨text,mem,fn⟩ := WordHelpers.group g selected site
  exact ⟨text,mem,meaning fn⟩

end ViveProofs.Renderer.Packed
