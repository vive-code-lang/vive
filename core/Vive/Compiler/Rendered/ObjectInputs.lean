-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.ObjectWorkers
import Vive.Core.Native.ObjectC.Incoming.Image

namespace Vive.Compiler.Rendered.ObjectInputs
open Core
open Reference.FrameOccupancy.Composition (Inputs)
open ObjectWorkers (signature transport)

abbrev Link (source target : Checked) (root symbol : String) (u : C.TranslationUnit) :=
  Chain source target root symbol u (fun p _ => Native.ObjectC.Incoming.Image p root symbol u)

/-- Checked source-to-worker optimization followed by independent
    readback of each incoming slice and scalar/aggregate C block. -/
structure Certificate (source : Checked) (l : Native.Lowering) (root : String) (u : C.TranslationUnit) where
  link : Link source l.graph root (l.toModule.symbol root) u
  records : source.records = link.target.graph.records
  slots : signature link.original.decl = signature link.image.proc.decl
  mode : link.original.decl.args.any (fun s => s.ty matches .slice ..)

theorem Certificate.inputs (cert : Certificate p l root u) (init : Inputs p.records cert.link.original.decl args) :
    Inputs cert.link.target.graph.records cert.link.image.proc.decl args := by
  rw [←cert.records]; exact transport cert.slots init

def inspect (graph : Checked) (l : Native.Lowering) (root : String) (u : C.TranslationUnit) :
    Result (Certificate graph l root u) := do
  let sym := l.toModule.symbol root
  let link : Link graph l.graph root sym u ← composeWith graph l.graph root sym u
    (fun p _ => (Native.ObjectC.Incoming.inspect p root sym u).mapError (·.reason)) (Optimization.choices l)
  if h : graph.records = link.target.graph.records ∧ signature link.original.decl = signature link.image.proc.decl ∧
      link.original.decl.args.any (fun s => s.ty matches .slice ..) then
    return ⟨link,h.1,h.2.1,h.2.2⟩
  throw "incoming slice parameter layout differs"

structure Emission (graph : Checked) (l : Native.Lowering) (root : String) where
  compiled : Emitted l
  certificate : Certificate graph l root compiled.unit

def verify (graph : Checked) (l : Native.Lowering) (root : String) : Result (Emission graph l root) := do
  let code ← Emitted.read l
  return ⟨code,← inspect graph l root code.unit⟩

end Vive.Compiler.Rendered.ObjectInputs
