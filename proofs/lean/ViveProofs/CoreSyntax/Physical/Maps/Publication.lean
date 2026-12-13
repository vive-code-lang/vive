-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Header
import ViveProofs.CoreSyntax.Linked.Source

/-! A concrete map produces one procedure at declaration admission. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (Line MapSpec Proc)
open Vive.Frontend (locatedLine Inputs)

def site (path : String) (d : Vive.Source.Declaration) :=
  Vive.Frontend.locatedDelegate (locatedLine path d.header) d

def issued (s : MapSpec) (where_ : Line) := {s with issuer? := where_.issuers[1]?.join}

def start (hidden : Bool) (args : List String) := if hidden then "private"::"map"::args else "map"::args

theorem classified (head : d.header.words = start hidden args) :
    Inputs.classify path d = .ok item ↔ ∃ h s, HeaderForm args h ∧ Resolved h hidden s ∧
      item = .proc (worker (site path d) hidden d.sourceName? h s) := by
  have same : (locatedLine path d.header).words = d.header.words := rfl
  cases hidden <;>
    simp [Inputs.classify,Inputs.worker,Inputs.nominalHead,Vive.Source.Declaration.words,
      Vive.Source.Declaration.isPrivate,head,same,start,pure_bind,Header.bind_iff,mapping_iff,
      pure,Except.pure,exists_and_left] <;> simp only [eq_comm] <;> constructor
  all_goals first
  | rintro ⟨_,⟨hd,form,s,resolved,rfl⟩,eq⟩; exact ⟨hd,form,s,resolved,eq⟩
  | rintro ⟨hd,form,s,resolved,eq⟩; exact ⟨_,⟨hd,form,s,resolved,rfl⟩,eq⟩

def Published (file : String) (where_ : Line) (hidden : Bool) (source : Option String) (args : List String) (ps : List Proc) :=
  ∃ h s, HeaderForm args h ∧ Resolved h hidden s ∧
    {((issued s where_).declaration h.name file where_.location hidden) with sourceName := source.getD h.name} ∈ ps

theorem emitted (h : Linked.Plan ms files scope out) (unit : m ∈ ms) (decl : d ∈ m.declarations.toList)
    (head : d.header.words = start hidden args) :
    Published (m.file.getD "") (site (m.file.getD "") d) hidden d.sourceName? args out.program.procs := by
  obtain ⟨f,read⟩ := (Linked.mapped _ _ h.sources).1 _ unit
  obtain ⟨_,hit⟩ := Linked.classified read decl
  rw [(Linked.inventory read).1] at hit
  obtain ⟨hd,s,form,spec,rfl⟩ := (classified head).mp hit
  obtain ⟨file,scanned,p,here,issued⟩ := h.each unit decl hit
  let ln := site (m.file.getD "") d
  change Except.ok {((Maps.issued s ln).declaration hd.name file.path ln.location hidden) with
    sourceName := d.sourceName?.getD hd.name} = Except.ok p at issued
  rw [(Linked.inventory scanned).1] at issued
  exact ⟨hd,s,form,spec,Except.ok.inj issued ▸ here⟩

end ViveProofs.CoreSyntax.Physical.Maps
