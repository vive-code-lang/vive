-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Resources.Threaded.Execution
import ViveProofs.ABI.Resources.Public

/-! Recover the recursive release walker from the used C export.
Every site restores its caller. The entire traversal agrees with
the typed source release at its value’s finite nesting depth. -/
namespace ViveProofs.ABI.Resources.Threaded

open Vive.C.Resources
open Vive.Core
open Vive.Compiler.Rendered (Request)
open Vive.Compiler.Rendered.Resources (recursive threaded)
open Vive.C.Resources.Threaded (Symbols Frame Site Geometry Parents Resident)
open ViveProofs.ABI.Mapped.Owners (Paired)

abbrev File (files : Vive.Source.Files) (root : String) (req : Request) (ty : Ty) :=
  ViveProofs.ABI.Resources.File files root req ty recursive

def verifyFiles (files : Vive.Source.Files) (root : String) (ty : Ty) (req : Request := {symbol := "vive_entry"}) :
    Result (File files root req ty) :=
  verifyWith threaded files root ty req

def steps (output : Result Vive.C.Export) (header : String) (frame : Frame) (targets : Symbols) (depth : Nat)
    (value : Payload) := do
  let code ← output.toOption
  Vive.C.Resources.Threaded.run code.unit.declarations header frame targets depth value

def dispose (output : Result Vive.C.Export) (header : String) (frame : Frame) (targets : Symbols) (depth : Nat)
    (value : Payload) (observe : Bool) (l : Vive.C.Mapped.Owners.Ledger) := do
  let (out,log) ← steps output header frame targets depth value
  let api ← Vive.C.Mapped.Owners.Runtime.Parser.library observe header
  return (out,← Trace.replay api.link l log)

variable (f : File files root req ty)

def File.image : Vive.C.Resources.Threaded.Image f.product.unit.declarations (Native.RecursiveDrop.walkName f.entry.lowering.layout) :=
  let i := f.dtor.checked.image
  ⟨i.program,i.location,i.issued,i.closed⟩

def File.targets := symbols f.entry.lowering.layout ty

abbrev File.Holds (n : Nat) (x : Payload) (v : Reference.Value) :=
  RepresentsIn f.dtor.checked.image.family n f.dtor.checked.shape x v

theorem File.walker :
    ∃ p, Location.get? f.product.unit.declarations f.image.location = some p ∧
      Declared f.product.unit p ∧ Vive.C.Resources.Threaded.parse p = some f.image.program := by
  obtain ⟨ts,seen,parsed⟩ := f.image.tokens
  exact ⟨ts,seen,occurs (included (in_section seen)),parsed⟩

theorem File.restoration (site : Site) (call_ : site ∈ f.image.program.sites)
    (g : Geometry) (stack : Parents) (caller : Resident) (input : Storage)
    (usable : caller.mode.position index = index) (saved : stack frame = some (caller.pick index)) :
    ∃ child, f.image.program.loops[site.target]? = some child ∧
      Vive.C.Resources.Threaded.visit g child stack frame base index site input = some ⟨frame,base,index,site.pc⟩ :=
  f.image.returned site call_ g stack caller input usable saved

theorem File.steps (frame : Frame) (rt : Header.Checked header) (rep : f.Holds n x value) :
    Threaded.steps (req.emit f.source root) header frame f.targets n x = some (x.cleared,x.trace) := by
  have seen : (req.emit f.source root).toOption = some f.product := congrArg Except.toOption f.issued
  unfold Threaded.steps Vive.C.Resources.Threaded.run
  rw [seen,rt.parsed]
  change Vive.C.Resources.Threaded.execute _ Header.Library.expected.link frame f.targets n x = _
  rw [Header.links]
  exact step f.dtor.checked frame rep

theorem File.disposes (frame : Frame) (rt : Header.Checked header) (own : Vive.C.Mapped.Owners.Runtime.Checked observe header)
    (rep : f.Holds n x value) (prior : Paired l m) :
    dispose (req.emit f.source root) header frame f.targets n x observe l = some (x.cleared,applied l x.trace) ∧
      Paired (applied l x.trace) (Reference.release value m) := by
  refine ⟨?_,paired rep prior⟩
  simp [dispose,f.steps frame rt rep,own.read,Mapped.Owners.Header.linked own,replay]

/-- Each represented tree has a finite nesting depth. Any greater depth
    yields the same termination, allocation snapshot and receipt list. -/
theorem File.terminates (frame : Frame) (rt : Header.Checked header)
    (own : Vive.C.Mapped.Owners.Runtime.Checked observe header)
    (finite : ∃ n, f.Holds n x value) (prior : Paired l m) :
    ∃ depth, ∀ n, depth ≤ n →
      dispose (req.emit f.source root) header frame f.targets n x observe l = some (x.cleared,applied l x.trace) ∧
        Paired (applied l x.trace) (Reference.release value m) := by
  obtain ⟨d,w⟩ := finite
  exact ⟨d,fun _ more => f.disposes frame rt own (w.deeper more) prior⟩

end ViveProofs.ABI.Resources.Threaded
