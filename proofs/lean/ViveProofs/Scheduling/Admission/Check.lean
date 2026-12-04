-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Origin
import ViveProofs.Scheduling.Admission.Graph
import ViveProofs.Scheduling.Lexical.Outcome

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

variable {α : Type} [Origin α] {src : Result α}

open Vive.Compiler.Correspondence.Lexical (Denials)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Program)
open ViveProofs.Expressions

abbrev Instance (c : Translation src compiled root target nominal selection) (denials : Denials) (mask : Mask) :=
  Lexical.Certificate (Origin.program c.front)
    (mask.graph c.graph) root target denials nominal

/-- Check one proposed correspondence between declined lexical
    observations and generated dispatch sites. The lexical
    interpretation still follows the full authored continuation. -/
def certify (c : Translation src compiled root target nominal selection) (denials : Denials) (mask : Mask) :
    Result (Instance c denials mask) := do
  let graph := mask.graph c.graph
  let source ← Origin.check c.front graph c.names root target denials nominal .packet c.input
  Lexical.connect source

theorem Instance.worker {c : Translation src compiled root target nominal selection} (h : Instance c ds mask) :
    h.proc = mask.proc c.lexical.entry.proc := by
  have selected := h.lexical.selected
  rw [Mask.lookup,c.lexical.selected] at selected
  exact Option.some.inj selected.symm

end ViveProofs.Scheduling.Admission
