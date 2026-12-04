-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Publication
import ViveProofs.Packages.Records.Bounds

namespace ViveProofs.Packages.Declarations
open Vive.Core Vive.Compiler.Package
open Typing.Nominals (Admitted dependencies origin_iff Ranked)
open Records (Valid)
open Publication (Snapshot)

private theorem included_edges (unique : (rs.map Record.name).Nodup) (sub : keep ⊆ rs) :
    dependencies keep ⊆ dependencies rs := by
  intro e m
  cases origin_iff.mp m with
  | @field n args key t x r f hr hf loc slot used =>
    cases seen : findDecl? keep Record.name n
    · simp [seen] at slot
    obtain ⟨target,name⟩ := findDecl?_member seen
    have row := findDecl?_named unique (sub target)
    rw [name] at row
    exact origin_iff.mpr (.field (sub hr) hf loc (by simpa [seen,row] using slot) used)

theorem restrict (ok : Valid rs) (sub : keep.Sublist rs) : Valid keep := by
  obtain ⟨rank,_,proof,_⟩ := ok.growth.ranks
  have local_ : Ranked keep rank := fun _ h => proof _ (included_edges ok.distinct sub.subset h)
  exact ⟨local_.admitted,(sub.map Record.name).nodup ok.distinct⟩

theorem checked (done : checkPackage p imports memo Snapshot.mk = .ok s) : Valid s.checked.records := by
  obtain ⟨_,_,prepared,eq⟩ := Admission.prepared_output done
  cases eq
  exact ⟨Admission.prepared_nominals prepared,Admission.records_distinct prepared⟩

theorem selected_record (h : Publication.ImageRows s lib image) :
    r ∈ image.records ↔ r ∈ s.checked.records ∧ ∃ header ∈ image.headers, header.file = some r.origin := by
  rw [h.records]
  simp

theorem admitted (ok : admit identity modules deps previous origins hidden refine_ edits = .ok result) :
    Valid result.image.records := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ran,_,h⟩ := Publication.admitted_image ok
  rw [h.records]
  exact restrict (checked ran) List.filter_sublist

end ViveProofs.Packages.Declarations
