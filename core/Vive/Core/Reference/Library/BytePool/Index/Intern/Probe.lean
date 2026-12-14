-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Index.Intern.Frame
import Vive.Core.Reference.Library.BytePool.Index.Lookup

namespace Vive.Core.Reference.Library.BytePool.Index.Intern
open Adapter
private def labels : Lookup Mark Data := ⟨.cells,.atom .pool,.query,.mask,.raw,.hash,.pos,.ordinal⟩

theorem Input.growth (x : Input) : x.write.units ≤ x.work cached := by unfold work;omega

private theorem describes (a : State s) : labels.Describes cached s.hit (world cached s a) a.x.toRequest := by
  refine ⟨?_,Nat.le_trans (Nat.le_max_left ..) a.x.growth,rfl,rfl,?_⟩
  · intro h;subst cached;exact Nat.le_add_left _ _
  · unfold Index.spec
    dsimp only
    rw [a.x.toRequest.indexed,a.found];cases s.hit <;>rfl

def lookup? [DecidableEq Instr] (cached : Bool) (s : Phase) (p : Checked) : Summarize (world cached s) p :=
  labels.worker? p (fun a=>a.x.toRequest) describes
end Vive.Core.Reference.Library.BytePool.Index.Intern
