-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Worker
import ViveProofs.Renderer.Floating.Hosted.Worker
import Vive.Compiler.RenderedFloating.Hosted

/-!
# A selected file through nested calls and the ambient environment

The selected source graph and the actual rendered worker are the
two endpoints of the certificate. For every typed parameter row,
the C trace and the provider-extended source execution have exactly
the same status, visible arguments and final host state. The
platform condition concerns ordinary Core floating calculations.
Bit-transport workers meet it for any ordinary arithmetic platform.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference
open Vive.Compiler.RenderedFloating.Hosted (Issued inspect)

abbrev FileCertificate (files : Vive.Source.Files) (name : String) :=
  Floating.FileCertificate files name Vive.Compiler.RenderedFloating.Hosted.Issued

def certifyFile (files : Vive.Source.Files) (name : String) : Result (FileCertificate files name) :=
  certifyFileWith Vive.Compiler.RenderedFloating.Hosted.inspect files name

def SourceRun (p : Checked) (name : String) (policy : RunPolicy) (host : Environment p σ)
    (args : Slots) (mem : Memory) (before : σ) (ok : Bool) (values : Slots) (after : σ) :=
  ∃ q slots, p.findProc? name = some q ∧
    Execution p policy host (Machine.frame q args) [] mem before (.returned ok slots) mem after ∧
    visible q.decl slots = values

def Emitted {p : Checked} (l : Native.Lowering) (n : String) (d : Proc) (platform : Vive.C.Floating.Platform) (host : Environment p σ)
    (args : Slots) (before : σ) (ok : Bool) (values : Slots) (after : σ) :=
  ∃ u w k store, l.render = .ok u ∧ Vive.C.Floating.Program.resolve u.definitions (l.toModule.symbol n) = some w ∧
    Trace u platform host k (.running w ⟨w.entry,Renderer.Floating.initial w args⟩ []) before (.returned ok store) after ∧
    observed d ok store = values

theorem issued_iff {host : Environment p σ} (c : Vive.Compiler.RenderedFloating.Hosted.Issued p l name)
    (args : Inputs c.image xs) (model : Compatible c.image platform) :
    Emitted l name c.image.proc.decl platform host xs start ok values stop ↔
      SourceRun p name policy host xs mem start ok values stop := by
  unfold Emitted SourceRun
  simp only [c.rendered, c.image.selected, Except.ok.injEq, Option.some.injEq, exists_and_left]
  simp only [exists_eq_left', c.image.resolved, Option.some.injEq]
  exact worker_iff c.image args model

theorem file_iff (c : FileCertificate files name) {host : Environment c.translation.selected.graph σ} (args : Inputs c.issued.image xs)
    (model : Compatible c.issued.image platform) :
    Emitted c.lowering name c.issued.image.proc.decl platform host xs start ok values stop ↔
      SourceRun c.translation.selected.graph name policy host xs mem start ok values stop :=
  issued_iff c.issued args model

theorem file_bits (c : FileCertificate files name) {host : Environment c.translation.selected.graph σ} (args : Inputs c.issued.image xs)
    (onlyBits : c.issued.image.primitives = []) :
    Emitted c.lowering name c.issued.image.proc.decl platform host xs start ok values stop ↔
      SourceRun c.translation.selected.graph name policy host xs mem start ok values stop :=
  file_iff c args (Group.Compatible.raw onlyBits)

end ViveProofs.Renderer.Floating.Hosted
