-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Resources.Public
import Vive.C.Resources.Aligned.Metadata
import Vive.C.Resources.Aligned.Trace
import Vive.C.Resources.Aligned.Provenance

/-! Bind a complete group of object-allocated destructors to the
selected C unit. The traversal produces exactly the source release
inventory, together with the actual allocator tuple and original
pointer at each non-null backing. The witness fixes one element
layout and container family for the storage methods in this group. -/
namespace ViveProofs.ABI.Resources.Aligned

open Vive.Core
open Vive.Compiler.Rendered (Request)
open Vive.Compiler.Rendered.Resources (objects aligned selection inspectAllWith)
open Vive.C.Resources.Aligned (Profile Pointers Backs Runtime Step recorded Layout)
open Vive.C.Resources (Payload)
open Vive.C.Mapped.Owners (Ledger)
open ViveProofs.ABI.Mapped.Owners (Paired)
variable {files : Vive.Source.Files} {root : String} {ty : Ty} {req : Request} {profile : Profile}

abbrev File (files : Vive.Source.Files) (root : String) (req : Request) (ty : Ty) (profile : Profile) :=
  Resources.File files root req ty (objects profile)

def verify (profile : Profile) := Resources.verifyWith (aligned profile)

theorem of_selection (compiled : Vive.Compiler.fromFiles files = .ok source)
    (selected : source.reachableNamed root = .ok (graph,names)) (ready : req.prepare graph root = .ok e)
    (issued : req.emit source root = .ok product)
    (ok : (inspectAllWith (aligned profile (Vive.C.Resources.read product.unit.declarations) e.lowering)).all (·.checked.isOk))
    (mem : ty ∈ selection e.lowering) :
    ∃ f : File files root req ty profile, f.product = product ∧ f.entry = e :=
  Resources.of_inspection compiled selected ready issued _ ok mem

def run (out : Result Vive.C.Export) (profile : Profile) (layout : Layout) (m : Pointers)
    (text name sym : String) (x : Payload) := do
  let p ← out.toOption
  Vive.C.Resources.Aligned.steps profile layout m p.unit.declarations text name sym x

variable (f : File files root req ty profile) {layout : Layout} {pointers : Pointers} {x : Payload}
variable (rt : Runtime text) (rep : Represents f.dtor.checked.plan.shape x value)
variable (owns : Backs profile.container (layout profile.element) pointers x.trace)
include rt rep owns

theorem File.steps :
    ∃ xs, run (req.emit f.source root) profile layout pointers text (f.entry.lowering.layout.ctype ty)
      (f.entry.lowering.layout.dropName ty) x = some (x.cleared,xs) ∧ xs.map Step.item = x.trace ∧
        ∀ item ∈ xs, item.ok text profile.container (layout profile.element) := by
  obtain ⟨xs,items,trace,correct⟩ := Vive.C.Resources.Aligned.collected rt owns
  refine ⟨xs,?_,trace,correct⟩
  have gone := rep.performs
  change f.dtor.checked.plan.shape.plan.runBy Vive.C.Resources.retire x = some (x.cleared,x.trace) at gone
  simp only [run,f.issued,Except.toOption,Vive.C.Resources.Aligned.steps,rt.clears,Option.bind_eq_bind,Option.bind,
    f.dtor.checked.plan.destructor,gone,items]
  rfl

omit rt rep owns

def dispose (out : Result Vive.C.Export) (profile : Profile) (layout : Layout) (m : Pointers)
    (host core : String) (observe : Bool) (name sym : String) (x : Payload) (book : Ledger) := do
  let api ← Vive.C.Mapped.Owners.Runtime.Parser.library observe core
  let (cleared,xs) ← run out profile layout m host name sym x
  return (cleared,xs,← Vive.C.Resources.Aligned.enact api.link book xs)

include rt rep owns

theorem File.disposes (helper : Vive.C.Mapped.Owners.Runtime.Checked observe core) (before : Paired book mem) :
    ∃ xs after_, dispose (req.emit f.source root) profile layout pointers text core observe (f.entry.lowering.layout.ctype ty)
      (f.entry.lowering.layout.dropName ty) x book = some (x.cleared,xs,after_) ∧
        xs.map Step.item = x.trace ∧ (∀ item ∈ xs, item.ok text profile.container (layout profile.element)) ∧
        after_ = recorded book (applied book x.trace) xs ∧ Paired after_ (Reference.release value mem) := by
  obtain ⟨xs,steps_,trace,ok⟩ := File.steps f rt rep owns
  have paid := paired rep before
  refine ⟨xs,_,?_,trace,ok,rfl,⟨paid.attempts,paid.owners,paid.released,paid.held⟩⟩
  simp [dispose,helper.read,steps_,Vive.C.Resources.Aligned.enact,trace,Mapped.Owners.Header.linked helper,replay]

end ViveProofs.ABI.Resources.Aligned
