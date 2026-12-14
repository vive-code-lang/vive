-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts.Constraints
import ViveProofs.CoreSyntax.Layouts.Inference.Index

/-! The body pass visits procedures and their instructions in
    declaration order. Each row retains its file and signature. -/
namespace ViveProofs.CoreSyntax.Layouts.Rules
open Vive.Frontend.Layouts
open Vive.Source (Line Procedure Module Declaration)

structure Row where
  file : String
  proc : Procedure
  line : Line

def contents (file : String) (d : Declaration) : List Row :=
  match d.procedure with
  | none => []
  | some p => d.body.toList.map (Row.mk file p)

def Program (ms : List Module) := Index.bindings ms contents

def Has (ms : List Module) (r : Row) :=
  ∃ m ∈ ms, ∃ d ∈ m.declarations.toList, m.file.getD "" = r.file ∧ d.procedure = some r.proc ∧ r.line ∈ d.body.toList

theorem program_iff : row ∈ Program ms ↔ Has ms row := by
  have each (file d) : row ∈ contents file d ↔ file = row.file ∧ d.procedure = some row.proc ∧ row.line ∈ d.body.toList := by
    cases row
    cases p : d.procedure <;> simp [contents,p,List.mem_map]
    constructor
    · rintro ⟨_,m,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,m⟩
    · rintro ⟨rfl,rfl,m⟩; exact ⟨_,m,rfl,rfl,rfl⟩
  simp only [Program,Index.contributed,each,Has]

def Row.caller (r : Row) (c : Catalog) := Vive.Frontend.Layouts.caller c r.file r.proc 1
def Row.step (c : Catalog) (s : Constraints) (r : Row) := (r.caller c).read s r.line

def Row.hints (c : Catalog) (r : Row) := (r.caller c).hints (arguments r.line)
def Row.elements (c : Catalog) (r : Row) := ((r.caller c).element? (arguments r.line)).toList
def Row.pairs (c : Catalog) (r : Row) := (r.caller c).pairs (arguments r.line)

def init (c : Catalog) : Constraints := ⟨c.signatures,{elements := {},adjacent := {},hostNames := c.hostNames}⟩

theorem run (ms : List Module) : constraints ms = (Program ms).foldl (Row.step (catalog ms)) (init (catalog ms)) := by
  let c := catalog ms
  have one (path d s) : c.body path s d = (contents path d).foldl (Row.step c) s := by
    cases p : d.procedure <;> simp [contents,p,Catalog.body,List.foldl_map,Row.step,Row.caller,caller,Vive.Analysis.withMembers]
  change foldDeclarations ms c.body (init c) = _
  rw [Index.fold_entries]
  unfold Program Index.bindings
  change (Index.entries ms).foldl _ (init c) = List.foldl (Row.step c) (init c) _
  generalize init c = s
  generalize Index.entries ms = es
  induction es generalizing s with
  | nil => rfl
  | cons e tail ih => rw [List.flatMap_cons,List.foldl_append,List.foldl_cons,ih,one]

def facts (ms : List Module) (project : Catalog → Row → List α) :=
  (Program ms).flatMap (project (catalog ms))

theorem facts_iff : item ∈ facts ms proj ↔ ∃ r, Has ms r ∧ item ∈ proj (catalog ms) r := by
  simp only [facts,List.mem_flatMap,program_iff]

end ViveProofs.CoreSyntax.Layouts.Rules

