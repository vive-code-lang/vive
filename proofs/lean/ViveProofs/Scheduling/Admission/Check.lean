-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Graph
import ViveProofs.Scheduling.Lexical.Outcome

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (Denials)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Program)
open ViveProofs.Expressions

abbrev Instance (c : Views.Certificate src compiled root target) (denials : Denials) (mask : Mask) :=
  Lexical.Certificate (Vive.Compiler.Correspondence.Lexical.Borrowed.Program.ofModule c.front.checked)
    (mask.graph c.graph) root target denials

/-- Check one proposed correspondence between declined lexical
    observations and generated dispatch sites. The lexical
    interpretation still follows the full authored continuation. -/
def certify (c : Views.Certificate src compiled root target) (denials : Denials) (mask : Mask) :
    Result (Instance c denials mask) := do
  let graph := mask.graph c.graph
  let source ← Vive.Compiler.Correspondence.Lexical.Borrowed.certifyFrontend c.front graph c.names root target denials
  Lexical.connect source

theorem Instance.worker {c : Views.Certificate src compiled root target} (h : Instance c ds mask) :
    h.proc = mask.proc c.lexical.entry.proc := by
  have selected := h.lexical.selected
  rw [Mask.lookup,c.lexical.selected] at selected
  exact Option.some.inj selected.symm

end ViveProofs.Scheduling.Admission
