-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Copies
import ViveProofs.Diagnostics.Clone.Image
import ViveProofs.Diagnostics.KeySources.Origin
import ViveProofs.Diagnostics.Signatures.Checked

/-! Declaration provenance across cloning, structural-key generation, rechecking and pruning. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open Signatures (Retains Linked Links FaultAt)

/-- The source of a declaration in an instantiated program. The
    structural-key library is itself read by the production frontend. -/
inductive Input (program : Program) : Program → Prop
  | submitted : Input program program
  | bundled (found : Vive.Frontend.fromFiles KeySources.files = .ok lib) : Input program lib.program

private def library := match Vive.Frontend.fromFiles KeySources.files with
  | .ok d => d.program.procs
  | .error _ => []

def catalog (p : Program) := p.procs ++ library

private theorem parent {p : Program} (mem : d ∈ catalog p) : ∃ q, Input p q ∧ d ∈ q.procs := by
  rcases List.mem_append.mp mem with direct|builtin
  · exact ⟨p,.submitted,direct⟩
  cases hit : Vive.Frontend.fromFiles KeySources.files <;> simp [library,hit] at builtin
  exact ⟨_,.bundled hit,builtin⟩

private theorem original {p : Program} (h : Linked p.procs out) : Linked (catalog p) out := by
  cases h with
  | ordinary h => exact .ordinary h
  | derived parent mem keep => exact .derived parent (List.mem_append_left _ mem) keep

private theorem fromTemplate (t : KeySources.Renamed d q targets) : Retains d q := by
  refine ⟨⟨t.origin,t.lexical,t.location⟩,?_⟩
  intro row member
  obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp member
  refine ⟨?_,fun fault => ⟨i,row,t.fault hit fault,rfl⟩⟩
  obtain ⟨src,read,rfl⟩ := t.site hit
  refine .inr ⟨i,_,read,?_⟩
  unfold Keys.renameCall
  split <;> rfl

private theorem templates (built : Keys.generate records requests name helpers = .ok out) : Links (catalog p) out := by
  intro worker mem
  obtain ⟨lib,read,role⟩ := KeySources.source built mem
  rcases role with ⟨_,_,direct⟩ | ⟨d,parent,_,t⟩
  · apply Linked.ordinary
    intro row member
    obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp member
    exact direct.noFault hit
  · exact .derived d (List.mem_append_right _ (by simpa [library,read] using parent)) (fromTemplate t)

private theorem assigned {o : Admission.Origin} (accepted : o.Produces p concrete excluded g)
    (made : Clone.InstanceRows g image copies) : Links (catalog p) copies := by
  intro worker mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  have b : i < image.named.length := made.1 ▸ (List.getElem?_eq_some_iff.mp hit).1
  let val := image.named[i]
  obtain ⟨q,found,_,present,done⟩ := made.2 i val.1 val.2 (getElem?_pos image.named i b)
  have member : q ∈ g.procs := by
    rw [Checked.findProc?_eq] at found
    exact List.mem_of_find?_eq_some found
  cases Option.some.inj (present.symm.trans hit)
  exact original ((Signatures.member accepted member).after (copy accepted member done))

theorem image {o : Admission.Origin} (accepted : o.Produces p concrete excluded g)
    (built : KeyLower.ConcreteImage.build g root inst requests = .ok img) : Links (catalog p) img.program.procs := by
  obtain ⟨copies,generated,eq,ins,keys⟩ := Clone.image built
  rw [eq,Links.append]
  exact ⟨assigned accepted ins,templates keys⟩

/-- The host fault belongs to a declaration in its original checker
    input or the bundled library, with the same source identity. -/
theorem origin {o : Admission.Origin} (accepted : o.Produces p concrete excluded g)
    (site : Sites.FaultRow g root target pc) :
    ∃ program, Input p program ∧ Nonempty (FaultAt program target.decl pc) := by
  obtain ⟨raw⟩ := Signatures.concrete site
  have prior := (image accepted site.recheck.built _ raw.member).after raw.related
  obtain ⟨src,mem,kept,idx,row,hit,eq⟩ := prior.source site.current site.words
  obtain ⟨program,input_,member⟩ := parent mem
  refine ⟨program,input_,⟨⟨src,member,kept,idx,row,hit,?_,site.line,site.current,eq⟩⟩⟩
  exact (congrArg Line.words eq).trans site.words

end ViveProofs.Diagnostics.Specialization
