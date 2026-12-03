-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Objects
import Vive.Core.Native.ObjectC.Machine.Image

namespace Vive.Compiler.Rendered.ObjectWorkers
open Core Native.ObjectC.Machine
open Reference.FrameOccupancy.Composition (Inputs)

def signature (q : Proc) := q.args.map (fun slot => (slot.ty,slot.live))

theorem transport (eq : signature q = signature d) (arg : Inputs rs q s) : Inputs rs d s := by
  have arity : q.args.length = d.args.length := by simpa [signature] using congrArg List.length eq
  have same (i : Nat) (a : Slot) (h : d.args[i]? = some a) :
      ∃ b, q.args[i]? = some b ∧ b.ty = a.ty ∧ b.live = a.live := by
    have p := congrArg (fun xs => xs[i]?) eq
    cases hd : q.args[i]? <;> simp [signature,h,hd] at p
    exact ⟨_,rfl,p⟩
  refine ⟨arg.arity.trans arity,?_,?_,?_⟩
  · intro i a h
    obtain ⟨b,h,_,e⟩ := same i a h
    rw [←e]; exact arg.present _ _ h
  · intro i a h live view
    obtain ⟨b,h,t,e⟩ := same i a h
    exact arg.views _ _ h (e.trans live) (by rwa [t])
  · intro i a h live
    obtain ⟨b,h,t,e⟩ := same i a h
    rw [←t]; exact arg.stored _ _ h (e.trans live)

abbrev Link (source target : Checked) (root symbol : String) (u : C.TranslationUnit) :=
  Chain source target root symbol u (fun p _ => Native.ObjectC.Machine.Image p root symbol u)

/-- Connect an independently parsed C worker to the original
    selected graph through a checked optimizing transformation. -/
structure Certificate (source : Checked) (l : Native.Lowering) (root : String) (u : C.TranslationUnit) where
  link : Link source l.graph root (l.toModule.symbol root) u
  records : source.records = link.target.graph.records
  slots : signature link.original.decl = signature link.image.proc.decl

theorem Certificate.inputs (cert : Certificate graph l root u) (init : Inputs graph.records cert.link.original.decl args) :
    Inputs cert.link.target.graph.records cert.link.image.proc.decl args := by
  rw [←cert.records]
  exact transport cert.slots init

def inspect (graph : Checked) (l : Native.Lowering) (root : String) (u : C.TranslationUnit) :
    Result (Certificate graph l root u) := do
  let sym := l.toModule.symbol root
  let link : Link graph l.graph root sym u ← composeWith graph l.graph root sym u
    (fun p _ => (Native.ObjectC.Machine.inspect p root sym u).mapError (fun e => s!"{e.procedure}:{e.pc.getD 0} {e.reason}"))
    (Optimization.choices l)
  if params : graph.records = link.target.graph.records ∧ signature link.original.decl = signature link.image.proc.decl then
    return ⟨link,params.1,params.2⟩
  throw "source and worker input types differ"

structure Emission (graph : Checked) (l : Native.Lowering) (root : String) where
  compiled : Emitted l
  certificate : Certificate graph l root compiled.unit

def verify (graph : Checked) (l : Native.Lowering) (root : String) : Result (Emission graph l root) := do
  let code ← Emitted.read l
  return ⟨code,← inspect graph l root code.unit⟩

structure Issued (r : Request) (input : Checked) (name : String) where
  object : Objects.Issued r input name
  certificate : Certificate object.source object.artifact.callable.lowering name object.artifact.product.unit

def exported (r : Request) (p : Checked) (name : String) : Result (Issued r p name) := do
  let object ← (Objects.verify r p name).mapError (·.reason)
  return ⟨object,← inspect object.source object.artifact.callable.lowering name object.artifact.product.unit⟩

end Vive.Compiler.Rendered.ObjectWorkers
