-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Copies
import ViveProofs.Diagnostics.Clone.Image
import ViveProofs.Diagnostics.KeySources.Origin
import ViveProofs.Diagnostics.Signatures.Checked

/-! Provenance of every specialized declaration before rechecking by the ordinary compiler. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open Signatures (Issued Linked Links FaultAt Inventory)

abbrev Request := Keys.Kind × Ty

/-- The exact source of one worker submitted for ordinary rechecking.
    A synthesized worker has a particular request and symbol. -/
inductive Producer (p : Program) (requests : List Request) (img : KeyLower.ConcreteImage) (worker : Proc) : Prop where
  | copy (source : Issued p.procs [] worker)
  | direct (requested : request ∈ requests) (shape : KeySources.Direct (img.keyName request.1 request.2) worker)

private theorem assigned {o : Admission.Origin} (accepted : o.Produces p concrete excluded g)
    (made : Clone.InstanceRows g image copies) : Inventory p.procs [] copies := by
  intro worker mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  have b : i < image.named.length := made.1 ▸ (List.getElem?_eq_some_iff.mp hit).1
  let val := image.named[i]
  obtain ⟨q,found,_,present,done⟩ := made.2 i val.1 val.2 (getElem?_pos image.named i b)
  have member : q ∈ g.procs := by
    rw [Checked.findProc?_eq] at found
    exact List.mem_of_find?_eq_some found
  cases Option.some.inj (present.symm.trans hit)
  exact (Signatures.issued accepted member).after (copy accepted member done)


theorem producer {o : Admission.Origin} (accepted : o.Produces p concrete excluded g)
    (built : KeyLower.ConcreteImage.build g root inst requests = .ok img) (mem : q ∈ img.program.procs) :
    Producer p requests img q := by
  obtain ⟨copies,generated,eq,ins,keys⟩ := Clone.image built
  rw [eq] at mem
  rcases List.mem_append.mp mem with own|key
  · exact .copy (assigned accepted ins _ own)
  obtain ⟨_,need,direct⟩ := KeySources.source keys key
  exact .direct need direct

theorem image {o : Admission.Origin} (accepted : o.Produces p concrete excluded g)
    (built : KeyLower.ConcreteImage.build g root inst requests = .ok img) : Links p.procs img.program.procs := by
  intro w member
  cases producer accepted built member with
  | copy source => exact source.linked
  | direct _ shape =>
    apply Linked.ordinary
    intro row mem
    obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp mem
    exact shape.noFault hit

/-- A host fault belongs to an original checker input at the same source location. -/
theorem origin {o : Admission.Origin} (accepted : o.Produces p concrete excluded g)
    (site : Sites.FaultRow g root target pc) : Nonempty (FaultAt p target.decl pc) := by
  obtain ⟨raw⟩ := Signatures.concrete site
  exact ((image accepted site.recheck.built _ raw.member).after raw.related).faultAt site.current site.words

end ViveProofs.Diagnostics.Specialization
