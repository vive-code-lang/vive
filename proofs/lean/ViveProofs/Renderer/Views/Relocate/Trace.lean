-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Relocate.State
import ViveProofs.Renderer.Views.ScalarTrace

/-! An uninterrupted sequence of plain C rows runs in the single
    worker interpreter and forms a closed passage under any
    enclosing resolver and caller stack. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

variable {w : C.Views.Worker} {p : Plan} (c : Check w p) (s : C.Views.Slots)

def point (phase : Phase) (t : Cells) (m : Heap) : C.Views.Frame := ⟨c.route.label p phase,board c s t,m⟩

abbrev Steps (n : Nat) (x : Phase) (a : Cells) (m : Heap) (y : Phase) (t : Cells) (out : Heap) :=
  ScalarTrace w n (point c s x a m) (.running (point c s y t out))

def phaseSteps (ph : Phase) := (c.route.row w p ph).2
def cursorSteps : Nat := phaseSteps c .advanceSecond + phaseSteps c .advanceFirst

private theorem through (hit : (actionAt w l).1 = some b) (ok : scalarRow b)
    (ran : b.eval w.vars slots heap = some (.running f)) :
    ScalarTrace w (actionAt w l).2 ⟨l,slots,heap⟩ (.running f) := by
  unfold actionAt at hit ⊢
  split at hit
  · rename_i dst jump
    exact (ScalarTrace.one jump rfl (s := slots) (m := heap) rfl).then_ (ScalarTrace.one hit ok ran)
  · exact ScalarTrace.one hit ok ran

theorem movement (ran : (c.route.block p x).eval w.vars (board c s a) m = some (.running (point c s y t out))) :
    Steps c s (phaseSteps c x) x a m y t out := by
  have good : scalarRow (c.route.block p x) := by cases x <;> rfl
  have hit := c.row x
  cases x <;> first | exact ScalarTrace.one hit good ran | exact through hit good ran

end ViveProofs.Renderer.Views.Relocate
