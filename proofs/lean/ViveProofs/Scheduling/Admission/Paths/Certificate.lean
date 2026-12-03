-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Paths.Physical
import ViveProofs.Scheduling.Admission.Groups.Catalog

namespace ViveProofs.Scheduling.Admission.Paths
open Vive.Core Reference

open Vive.Compiler.Correspondence.Selection (Names)
open Vive.Compiler.Correspondence.Lexical (resolveFiles resolveText)

def expand (src : Result Frontend) (root : String) := src.map (fun f => source f root)

def install (b : Copies.Table) (names : Names) : Selector := fun g _ => .ok (b.graph g,names)

/-- A source call path names its own set of launches. Their
    copies retain a projection to the actual selected graph. -/
structure Certificate (src : Result Frontend) (compiled : Result Checked) (root target : String) (nominal := false) where
  input : Checked
  built : compiled = .ok input
  graph : Checked
  names : Names
  selected : input.prepareRoots target = .ok (graph,names)
  table : Copies.Table
  valid : table.valid graph
  entry : table.origin target = target
  groups : Groups.Catalog (expand src root) (.ok graph) root target nominal (install table names)

def certify (src : Result Frontend) (compiled : Result Checked) (root target : String) (nominal := false) :
    Result (Certificate src compiled root target nominal) :=
  match compiled with
  | .error why => .error why
  | .ok input =>
    match chosen : input.prepareRoots target with
    | .error why => .error why
    | .ok (g,names) => do
      let program := expand src root
      let table ← (← program).propose g names root target
      if h : table.valid g ∧ table.origin target = target then
        let family ← translate program (.ok g) root target nominal (install table names)
        return ⟨input,rfl,g,names,chosen,table,h.1,h.2,← Groups.check family⟩
      throw "a procedure copy redirects to a different lexical worker"

def certifyText (text root : String) (target := root) (nominal := false) :=
  certify (resolveText text) (Vive.Compiler.fromSource text) root target nominal

def certifyFiles (files : Vive.Source.Files) (root : String) (target := root) (nominal := false) :=
  certify (resolveFiles files) (Vive.Compiler.fromFiles files) root target nominal

namespace Certificate
variable (c : Certificate src compiled root target nominal)

abbrev unrestricted := c.groups.unrestricted
abbrev assumptions := c.groups.assumptions

theorem installed : c.groups.original.graph = c.table.graph c.graph := by
  have h := c.groups.original.selected
  rw [←Except.ok.inj c.groups.original.built] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

def projection : Copies.Projection c.groups.original.graph c.graph where
  name := c.table.origin
  proc := c.table.proc c.graph
  header := fun _ => rfl
  find := fun found => c.table.find (by rwa [←c.installed])
  code := fun _ here => c.table.code c.valid (by rwa [←c.installed])

abbrev worker := c.projection.proc c.groups.worker

theorem found : c.graph.findProc? target = some c.worker := by
  have named := c.projection.find c.groups.original.lexical.selected
  change c.graph.findProc? (c.table.origin target) = _ at named
  rwa [c.entry] at named

end Certificate

end ViveProofs.Scheduling.Admission.Paths
