-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Objects
import ViveProofs.Diagnostics.Debug.Definition

namespace ViveProofs.Renderer.Objects
open Vive.Core Native.ObjectC
open Diagnostics.Debug.Definition (Includes joined)
open Vive.Compiler.Rendered.Objects (Artifact)
variable {f : Optimizer.Workers.Frame}

/-- The C worker selected by name occurs in the complete emitted
    text. Its own parsed label table supplies the certified tokens. -/
theorem included {u : Vive.C.TranslationUnit} (s : Captured e u.definitions sym pc op y n) :
    ∃ text w, Includes text u.render ∧ Vive.C.Objects.Parser.worker text = some w ∧
      w.name = sym ∧ w.fetch (Vive.C.label pc) = some s.tokens := by
  obtain ⟨text,h,w,parsed,name,block⟩ := s.worker
  exact ⟨text,w,(joined (List.mem_append_right _ h) _).after _,parsed,name,block⟩

/-- The selected object instruction in a complete exported artifact
    has matching C and reference executions at its reached label.
    The input premise concerns values and storage on entry to this
    block. The conclusion supplies both executions and their effects. -/
theorem exported (cert : Artifact req graph root action) (mem : f ∈ cert.callable.lowering.workerFrames)
    (flow : f.proc.reachable = .ok rows) (site : (.step (.object op) y n,pc) ∈ rows)
    (ok : Operands (Native.ScalarC.homes (cert.callable.lowering.emitter f)) env slots m op) :
    let l := cert.callable.lowering
    let sym := l.toModule.symbol f.proc.decl.name
    let defs := cert.product.unit.definitions
    ∃ (c : Captured (l.emitter f) defs sym pc op y n), ∃ text w,
      action = .ok cert.product ∧ Includes text cert.product.code ∧
      Vive.C.Objects.Parser.worker text = some w ∧ w.name = sym ∧ w.fetch (Vive.C.label pc) = some c.tokens ∧
      Paired policy (Native.ScalarC.homes (l.emitter f)) (Vive.C.label y) (Vive.C.label n) slots m op
        (Vive.C.Objects.execAt defs sym (Vive.C.label pc) c.emitted.certificate.ctx env m.regions) := by
  obtain ⟨c⟩ := cert.captures.site mem flow site
  obtain ⟨text,w,linked,parsed,name,at_⟩ := included c
  exact ⟨c,text,w,cert.emitted,linked,parsed,name,at_,c.exec ok⟩

end ViveProofs.Renderer.Objects
