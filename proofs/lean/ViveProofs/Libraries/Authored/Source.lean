-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Declarations.Projection

/-! An authored inventory retains a parsed file closure, its public
    interface and its independently checked program. Each row joins a
    declaration in the root to its published signature, including type
    parameters, ordinary exit occupancy and loan origins. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

abbrev Files := Vive.Source.Files
def parse (files : Files) := files.modules >>= Vive.Frontend.declarations

structure Inventory (files : Files) where
  declarations : Vive.Frontend.SourceDeclarations
  parsed : parse files=.ok declarations
  interface_ : Declarations.Interface
  projected : Declarations.ofProgram declarations.program=.ok interface_
  checked : Checked
  accepted : check declarations.program=.ok checked
  root : String := files.texts.head!.1

def discover (files : Files) : Result (Inventory files) :=
  match p : parse files with
  | .error e => .error e
  | .ok raw => match j : Declarations.ofProgram raw.program with
    | .error e => .error e
    | .ok api => match a : check raw.program with
      | .error e => .error e
      | .ok checked => .ok ⟨raw,p,api,j,checked,a,files.texts.head!.1⟩

theorem Inventory.admitted (i : Inventory files) : Vive.Compiler.fromFiles files = .ok i.checked := by
  have s := i.parsed
  unfold parse at s
  obtain ⟨modules,m,r⟩ := Result.bind_ok s
  simp only [Vive.Compiler.fromFiles,m,Vive.Compiler.check,r,bind,Except.bind,pure,Except.pure]
  exact i.accepted

structure Declaration where
  proc : Proc
  signature : Declarations.Procedure

/-- Inspect the exports of an imported module in the same checked environment. -/
def Inventory.inModule (i : Inventory files) (origin : String) := {i with root:=origin}
def Inventory.aliases (_i : Inventory files) (file : String) :=
  (files.names[file]?.toList.flatMap (fun names => names.procedures.toList))
def Inventory.spelling (i : Inventory files) (proc : Proc) :=
  let hit := (i.aliases proc.origin).find? (fun p => p.2 == proc.sourceName)
  (hit.map Prod.fst).getD proc.sourceName
theorem Inventory.authored (i : Inventory files) (proc : Proc) :
    i.spelling proc = proc.sourceName ∨ (i.spelling proc,proc.sourceName)∈i.aliases proc.origin := by
  unfold spelling
  cases h : (i.aliases proc.origin).find? (fun p => p.2 == proc.sourceName) with
  | none => exact .inl rfl
  | some name =>
    have ok := List.find?_some h
    have matched : name.2=proc.sourceName := eq_of_beq ok
    right
    change (name.1,proc.sourceName)∈i.aliases proc.origin
    rw [←matched]
    exact List.mem_of_find?_eq_some h

def Inventory.signature (i : Inventory files) (q : Proc) := i.interface_.procedures.find? (·.name == q.name)
def Inventory.exports (i : Inventory files) :=
  i.declarations.program.procs.filterMap fun q =>
    if q.origin=i.root ∧ q.isPrivate=false then (i.signature q).map (Declaration.mk q) else none

def Public (i : Inventory files) (d : Declaration) :=
  d.proc ∈ i.declarations.program.procs ∧ d.proc.origin=i.root ∧ d.proc.isPrivate=false ∧
    i.signature d.proc=some d.signature

theorem Inventory.exact (i : Inventory files) (d : Declaration) : d∈i.exports ↔ Public i d := by
  rw [exports,List.mem_filterMap]
  constructor
  · rintro ⟨q,mem,v⟩
    split at v
    · rename_i own
      cases h : i.signature q <;> simp [h] at v
      subst d
      exact ⟨mem,own.1,own.2,h⟩
    · contradiction
  · rintro ⟨mem,own,visible,api⟩
    refine ⟨d.proc,mem,?_⟩
    simp [own,visible,api]

abbrev Entry (i : Inventory files) := {d // d∈i.exports}
theorem Entry.public_ (e : Entry i) : Public i e.val := (i.exact _).mp e.property
theorem Entry.projected (e : Entry i) : e.val.signature∈i.interface_.procedures :=
  List.mem_of_find?_eq_some e.public_.2.2.2

end ViveProofs.Libraries.Authored
