-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Copies
import ViveProofs.Diagnostics.Clone.Image
import ViveProofs.Diagnostics.KeySources.Origin
import ViveProofs.Diagnostics.Signatures.Checked

/-! Provenance of every specialized declaration before rechecking by the ordinary compiler. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open Signatures (Retains Issued Inventory)

abbrev Request := Keys.Kind × Ty

/-- The exact source of one worker submitted for ordinary rechecking.
    A directly synthesized worker has a particular request and symbol.
    Loading a library template requires at least one request. -/
inductive Producer (p : Program) (requests : List Request) (img : KeyLower.ConcreteImage) (worker : Proc) : Prop where
  | copy (source : Issued p.procs [] worker)
  | template (requested : requests ≠ []) (loaded : Vive.Frontend.fromFiles KeySources.files = .ok lib)
      (parent : d ∈ lib.program.procs) (shape : Retains d worker)
  | direct (requested : request ∈ requests) (shape : KeySources.Direct (img.keyName request.1 request.2) worker)

private theorem fromTemplate (t : KeySources.Renamed (Keys.recipe d) q targets) : Retains d q := by
  refine ⟨⟨t.origin,t.lexical,t.location⟩,?_⟩
  intro row member
  obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp member
  refine ⟨?_,fun fault => ⟨i,row,t.fault hit fault,rfl⟩⟩
  obtain ⟨src,read,rfl⟩ := t.site hit
  refine .inr ⟨i,_,read,?_⟩
  unfold Keys.renameCall
  split <;> rfl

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


private theorem requested (ok : Keys.generate records requests name helpers = .ok out) (has : q ∈ out) :
    requests ≠ [] := by
  intro eq
  subst requests
  change Except.ok [] = Except.ok out at ok
  cases ok
  simp at has

theorem producer {o : Admission.Origin} (accepted : o.Produces p concrete excluded g)
    (built : KeyLower.ConcreteImage.build g root inst requests = .ok img) (mem : q ∈ img.program.procs) :
    Producer p requests img q := by
  obtain ⟨copies,generated,eq,ins,keys⟩ := Clone.image built
  rw [eq] at mem
  rcases List.mem_append.mp mem with own|helper
  · exact .copy (assigned accepted ins _ own)
  obtain ⟨lib,read,kind⟩ := KeySources.source keys helper
  rcases kind with ⟨req,need,direct⟩|⟨d,parent,_,t⟩
  · exact .direct need direct
  · exact .template (requested keys helper) read parent (fromTemplate t)

theorem keylessImage {o : Admission.Origin} (accepted : o.Produces p concrete excluded g)
    (built : KeyLower.ConcreteImage.build g root inst [] = .ok img) : Inventory p.procs [] img.program.procs := by
  intro q h
  cases producer accepted built h with
  | copy source => exact source
  | template need => exact (need rfl).elim
  | direct need => simp at need

end ViveProofs.Diagnostics.Specialization
