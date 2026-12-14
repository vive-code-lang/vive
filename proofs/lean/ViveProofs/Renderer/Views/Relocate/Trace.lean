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

theorem movement (ran : (c.route.block p x).eval w.vars (board c s a) m = some (.running (point c s y t out))) :
    Steps c s 1 x a m y t out := by
  have good : scalarRow (c.route.block p x) := by cases x <;> rfl
  exact ScalarTrace.one (c.row x) good ran

end ViveProofs.Renderer.Views.Relocate
