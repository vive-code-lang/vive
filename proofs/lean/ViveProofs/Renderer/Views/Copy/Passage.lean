-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Views.Worker.Passage
import ViveProofs.Renderer.Views.Copy.Initial

/-! Advance through one ordinary worker block with an arbitrary caller stack. -/
namespace ViveProofs.Renderer.Views.ByteCopy
open Vive C.Views C.Views.Copy C.Views.Program
variable {find : Resolver} {w : Worker} {s : Slots} {ks : List Saved}

def scalar (b : Block) := b matches .jump .. | .assign .. | .branch .. | .byte .. | .packed .. | .ret ..

private theorem noCall (same : w.fetch l = some b) (ok : scalar b) : ClosedAt find w l := by
  intro site hit
  cases Option.some.inj (same.symm.trans hit)
  contradiction

private theorem first (same : w.fetch l = some b) (ok : scalar b) (post : b.eval w.vars s m = some (.running f)) :
    advance find w ⟨l,s,m⟩ ks = .go w f ks := by
  cases b <;> first | contradiction | simp [advance,ordinary,same,C.Views.step,post]

theorem motion (same : w.fetch l = some b) (ok : scalar b) (post : b.eval w.vars s m = some (.running f)) :
    Passage find C.Views.Packed.portable 1 (.go w ⟨l,s,m⟩ ks) (.go w f ks) := by
  refine .step (noCall same ok) ?_
  rw [first same ok post]
  exact .done

end ViveProofs.Renderer.Views.ByteCopy
