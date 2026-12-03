-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Entry
import ViveProofs.Renderer.Views.Document.Packets
import ViveProofs.Renderer.Views.ABI.Linked
import Vive.Core.Reference.Fuel

/-! A functional library certificate determines the complete reply
    and edits of an emitted public C function. The worker may have
    a different instruction count after optimization. -/
namespace ViveProofs.Renderer.Views.Services
open Vive Vive.Core Reference Library
open C.Views.Runtime (Environment Active)
open ABI (Caller)
open Compiler.Rendered (Request)
open Renderer.Optimization (Completed)
variable {o : Supplied.Origin} {s : Supplied.Snapshot o}

abbrev Code (req : Request) (e : Libraries.Entry s root) := Artifact req e.graph root e.translation.input.program

def inspect (req : Request) (e : Libraries.Entry s root) : Result (Code req e) :=
  Views.inspect req e.graph root e.translation.input.program

theorem original {e : Libraries.Entry s root} (a : Code req e) : a.original = e.proc :=
  Option.some.inj (a.selected.symm.trans e.found)

theorem issued {e : Libraries.Entry s root} (a : Code req e) : (s.compile.bind fun i => req.emit i.program root) = .ok a.product := by
  simp only [e.translation.compiled,Except.bind]
  exact a.generated

/-- There is a finite public result. Every completed invocation
    delivers the specified words and source memory, including
    the exact byte writes for pointer result publication. -/
structure Delivered (a : Artifact req graph root origin) (env : Environment) (header : String) (macros : C.Scalar.Helpers)
    (h : Caller) (m final : Memory) (answer : Option (List UInt64)) : Prop where
  defined : ∀ fuel, ABI.linked a.product env header macros fuel h m.regions ≠ .undefined
  completes : ∃ n reply heap, ∀ fuel ≥ n, ABI.linked a.product env header macros fuel h m.regions = .returned reply heap
  replies : ∀ {fuel reply heap}, ABI.linked a.product env header macros fuel h m.regions = .returned reply heap →
    Document.Delivery a.header.wrapper h m final answer reply heap

private theorem same (left : Completed g q pol xs m val after_) (right : Completed g q pol xs m out final) :
    val = out ∧ after_ = final := by
  obtain ⟨_,_,first,rfl⟩ := left
  obtain ⟨_,_,other,rfl⟩ := right
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Machine.exec_unique first other)
  exact ⟨rfl,rfl⟩

variable {env : Environment} {h : Caller} (rt : C.Views.Runtime.Checked env.clang header)
variable (active : Active env h.bigEndian header) (macros : C.Scalar.Helpers)
include rt active

theorem completed (a : Artifact req graph root origin) (ok : ABI.Supplied a.header.wrapper h m)
    (done : Completed graph a.original policy (h.logical a.header.wrapper.outputs.length) m obs final) :
    Delivered a env header macros h m final (Document.packet a.header.wrapper obs) := by
  obtain ⟨n,r,y,run,_⟩ := ABI.returns a rt macros ok done
  refine ⟨?_,⟨n,r,y,?_⟩,?_⟩
  · intro k
    rw [ABI.linked_eq active]
    exact ABI.defined a rt macros ok k
  · intro k le
    rw [ABI.linked_eq active]
    exact ABI.returns_more a rt macros ok run le
  intro k reply heap ran
  obtain ⟨_,_,seen,effect⟩ := (ABI.linked_source_iff a rt active macros ok policy).mp ⟨k,ran⟩
  obtain ⟨rfl,rfl⟩ := same seen done
  exact Document.deliver effect ok.admitted

theorem resultAt {e : Libraries.Entry s root} (a : Code req e)
    (src : Libraries.ResultAt e policy cost args m status out final) (ok : ABI.Supplied a.header.wrapper h m)
    (slots : h.logical a.header.wrapper.outputs.length = args) (width : out.size = e.proc.decl.args.length) :
    Delivered a env header macros h m final (Document.packet a.header.wrapper (some (status,out.toList))) := by
  obtain ⟨_,t,ref,run⟩ := src
  have exec_ := run cost (Nat.le_refl _)
  simp [Scheduler.callable,show e.graph.procs.any Capabilities.usesSchedule = false from e.serial] at exec_
  have body : Returns e.graph policy cost (Machine.frame e.proc args) m status out final := ⟨t,exec_,ref⟩
  have ran := completed_prefix width body
  rw [←slots,←original a] at ran
  exact completed rt active macros a ok ran

end ViveProofs.Renderer.Views.Services
