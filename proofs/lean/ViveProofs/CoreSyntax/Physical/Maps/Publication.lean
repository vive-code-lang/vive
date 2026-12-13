-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Expansion
import ViveProofs.CoreSyntax.Linked.Source

/-! Each map header produces the worker for every selected layout
    assignment at typed declaration admission. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (MapSpec LayoutSet Proc Line)
open Vive.Core.Syntax (MapHeader RawProc)
open Vive.Frontend (locatedLine Inputs)
open Vive.Source (Declaration)

def start (hidden : Bool) (args : List String) := if hidden then "private"::"map"::args else "map"::args

theorem classified (head : d.header.words = start hidden args) :
    Inputs.classify path d = .ok (.proc (RawProc.pendingMap (locatedLine path d.header) hidden args)) := by
  have same : (locatedLine path d.header).words = d.header.words := rfl
  cases hidden <;> simp [Inputs.classify,Inputs.worker,Inputs.nominalHead,Declaration.words,head,same,start,pure,Except.pure,bind,Except.bind]

def spec (h : MapHeader) (hidden : Bool) (x : Instance) : MapSpec := {
  input := x.2.1, separateOutput := x.2.2, mapper := h.mapper, capture := h.capture, reverseInput := h.reverseInput,
  spawn? := Vive.Source.spawnPermission hidden h.spawn?}

def made (h : MapHeader) (path loc : String) (hidden : Bool) (x : Instance) :=
  (spec h hidden x).declaration x.1 path loc hidden

def Published (sets : List LayoutSet) (path : String) (location : String) (hidden : Bool) (args : List String) (procs : List Proc) :=
  ∃ h vs, HeaderForm args h ∧ Instances sets h.name h.src h.dst vs ∧
    ∀ x ∈ vs, made h path location hidden x ∈ procs

theorem emitted (h : Linked.Plan ms files scope out) (unit : m ∈ ms) (decl : d ∈ m.declarations.toList)
    (head : d.header.words = start hidden args) :
    Published scope.sets (m.file.getD "") (locatedLine (m.file.getD "") d.header).location hidden args out.program.procs := by
  obtain ⟨file,rs,scanned,expanded,workers⟩ := h.each unit decl (classified head)
  obtain ⟨request,vs,form,parsed,rfl⟩ := expand_iff.mp (Linked.problem_iff.mp expanded)
  refine ⟨request,vs,form,parsed,?_⟩
  intro x included
  obtain ⟨p,here,read⟩ := workers _ (List.mem_map.mpr ⟨x,included,rfl⟩)
  change Except.ok (made request file.path (locatedLine (m.file.getD "") d.header).location hidden x) = Except.ok p at read
  rw [(Linked.inventory scanned).1] at read
  rwa [Except.ok.inj read]

end ViveProofs.CoreSyntax.Physical.Maps
