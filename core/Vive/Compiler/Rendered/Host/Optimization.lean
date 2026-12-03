-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Host

/-! Reconstruct the generated worker graph and validate its relation
to the public Reference specialization. The worker still reads
the physical fields described by the original host schema. -/
namespace Vive.Compiler.Rendered.Host
open Core Native.MappedC.Bodies

def products (rs : List Record) :=
  ∀ r ∈ rs, r.isHostView = true → r.isHostOwned = false ∧ r.cases.isEmpty = true

instance : Decidable (products rs) := by unfold products; infer_instance

def candidate (e : Artifact input name req output) (host : HostEntry) (g : Checked) :=
  withSchema g ⟨host.program.records,e.binding⟩ e.product.unit.definitions

def Frame (source target : CheckedProc) := inputs source = inputs target ∧
  source.decl.args.length = target.decl.args.length

instance : Decidable (Frame src dst) := by unfold Frame; infer_instance

structure Optimized (e : Artifact input name req output) extends Head e where
  target : Checked
  checked : Optimization.Certificate host.program target name
  typed : ∃ notes, Typing.WellTyped host.program name notes
  forms : products host.program.records
  worker : Entry (candidate e host target) name e.result.image.wrapper
  params : Frame host.proc worker.group.root.proc

def optimized {e : Artifact input name req output} (h : Head e) : Result (Optimized e) := do
  let name_ := e.result.image.wrapper.call.target
  let p := h.host.program
  let ty ← (Typing.certify p name).mapError (·.reason)
  let low := (← req.prepare p name).lowering.graph
  let inspectBody := fun g (_ : Typing.Notes) => attach (candidate e h.host g) name e.result.image.wrapper
  let link ← Rendered.composeWith p low name name_ e.product.unit inspectBody
  let paired := link.image
  if ok : products p.records ∧ Frame h.host.proc paired.group.root.proc then
    return ⟨h,link.target.graph,link.optimization,⟨ty.val,ty.property⟩,ok.1,paired,ok.2⟩
  else throw "optimized worker requires a different host input frame"

inductive Certificate (e : Artifact input name req output) where
  | direct (im : Image e)
  | optimized (im : Optimized e)

def Certificate.head : Certificate e → Head e
  | .direct i => i.toHead
  | .optimized i => i.toHead

def Certificate.keys : Certificate e → List Key
  | .direct i => i.worker.group.keys
  | .optimized i => i.worker.group.keys

def Certificate.isDirect : Certificate e → Bool
  | .direct _ => true
  | .optimized _ => false

def verify (e : Artifact input name req output) : Result (Certificate e) := do
  let h ← prepare e
  match direct h with
  | .ok image => return .direct image
  | .error why =>
    let unit := Vive.C.Mapped.Body.parseUnit e.product.unit.definitions
    if (Vive.C.Mapped.Body.find unit e.result.image.wrapper.call.target).isNone then throw why
    return .optimized (← optimized h)

end Vive.Compiler.Rendered.Host
