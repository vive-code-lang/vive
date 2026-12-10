-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Configured
import ViveProofs.Renderer.Objects.Slices
import ViveProofs.Renderer.Objects.Literals
import ViveProofs.Renderer.Objects.Buffers.Wrapper
import ViveProofs.Renderer.Objects.Buffers.Growth
import ViveProofs.Renderer.Objects.Incoming.Public
import ViveProofs.Renderer.Objects.Managed.Public
import ViveProofs.Renderer.Objects.Incoming.Runtime
import ViveProofs.Renderer.Objects.Bulk.Public
import ViveProofs.Renderer.Objects.Bulk.Runtime
import ViveProofs.Diagnostics.Debug.Definition
import ViveProofs.Renderer.Objects.Providers.Published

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
    let sym := (l.emitter f).toModule.symbol f.proc.decl.name
    let defs := cert.product.unit.definitions
    ∃ (c : Captured (l.emitter f) defs sym pc op y n), ∃ text w,
      action = .ok cert.product ∧ Includes text cert.product.code ∧
      Vive.C.Objects.Parser.worker text = some w ∧ w.name = sym ∧ w.fetch (Vive.C.label pc) = some c.tokens ∧
      Paired policy (Native.ScalarC.homes (l.emitter f)) (Vive.C.label y) (Vive.C.label n) slots m op
        (Vive.C.Objects.execAt defs sym (Vive.C.label pc) c.emitted.certificate.ctx env m.regions) := by
  obtain ⟨c⟩ := cert.captures.site mem flow site
  obtain ⟨text,w,linked,parsed,name,at_⟩ := included c
  exact ⟨c,text,w,cert.emitted,linked,parsed,name,at_,c.exec ok⟩

/-- A composite's parsed declaration occurs in the complete C
    output, with the exact assertions for its geometry. -/
theorem asserted {u : Vive.C.TranslationUnit} (p : ABI.Physical (Vive.C.Objects.Declarations.registry u.declarations) name shape)
    (composite : Reference.ObjectCodec.composite shape) :
    ∃ d, ∃ g : Vive.C.Objects.Declarations.Written u.declarations d,
      Includes g.text u.render ∧ d.name = name ∧ d.geometry = shape.layout ∧
      g.body.checks.mapM (Vive.C.Objects.Declarations.Parser.assertion name) =
        some (Vive.C.Objects.Declarations.Parser.metrics d.form shape.layout) := by
  obtain ⟨d,hit,rfl,layout⟩ := p.header composite
  obtain ⟨g⟩ := Vive.C.Objects.Declarations.written hit
  exact ⟨d,g,(joined (List.mem_append_left _ g.source) _).after _,rfl,layout,by rw [←layout]; exact g.tests⟩

/-- The C target step takes only the complete artifact, its symbol
    and PC label, the physical values and allocations. The parsed
    declaration table supplies all aggregate layout information. -/
theorem source (cert : Artifact req graph root action) (mem : f ∈ cert.callable.lowering.workerFrames)
    (flow : f.proc.reachable = .ok rows) (site : (.step (.object op) y n,pc) ∈ rows)
    (ok : Operands (Native.ScalarC.homes (cert.callable.lowering.emitter f)) env slots m op) :
    let l := cert.callable.lowering
    let sym := (l.emitter f).toModule.symbol f.proc.decl.name
    ∃ (c : Linked (l.emitter f) cert.product.unit sym pc op y n), ∃ text w,
      action = .ok cert.product ∧ Includes text cert.product.code ∧
      Vive.C.Objects.Parser.worker text = some w ∧ w.name = sym ∧ w.fetch (Vive.C.label pc) = some c.tokens ∧
      Paired policy (Native.ScalarC.homes (l.emitter f)) (Vive.C.label y) (Vive.C.label n) slots m op
        (Vive.C.Objects.step cert.product.unit sym (Vive.C.label pc) env m.regions) := by
  obtain ⟨c⟩ := cert.captures.linked mem flow site
  obtain ⟨text,w,here,parsed,name,block⟩ := included c.toCaptured
  exact ⟨c,text,w,cert.emitted,here,parsed,name,block,c.exec ok⟩

end ViveProofs.Renderer.Objects
