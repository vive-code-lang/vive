-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Program
import Vive.Core.Reference.Provider.Execution

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Reference
variable {p : Checked} {seeds : Seeds} {root : String} {q worker : CheckedProc} {start s : Slots}
variable {mode : Mode} (cert : Program p root seeds mode)

structure Program.Active (q : CheckedProc) (start : Slots) : Prop where
  inside : q.decl.name ∈ cert.names
  found : p.findProc? q.decl.name = some q
  entry : Admits (usingFormals seeds q) start

private theorem named_ (found : p.findProc? name = some q) : q.decl.name = name := by
  rw [Checked.findProc?_eq] at found
  simpa using List.find?_some found

theorem Program.enter (at_ : p.findProc? root = some q) : cert.Active q start :=
  ⟨by rw [named_ at_]; exact cert.includes,by rw [named_ at_]; exact at_,
    Admits.unrestricted (show (seeds q.decl.name).all Option.isNone by rw [named_ at_]; exact cert.public_)⟩

theorem Program.call (parent : cert.Active q start) (ran : Provider.History p policy (mode.grant p) q start pc s)
    (call : q.code[pc]? = some (.step (.call nm ts ids windows) y n))
    (prepared : prepareCall s ids windows = .ok (some (values,parents)))
    (lookup : p.procs.find? (·.decl.name == nm) = some worker) :
    cert.Active worker (entrySlots worker values) := by
  have actual : p.findProc? worker.decl.name = some worker := by
    rw [Checked.findProc?_eq,show worker.decl.name = nm by simpa using List.find?_some lookup]
    exact lookup
  obtain ⟨identity,calls⟩ := cert.bodies _ parent.inside q parent.found
  have visited := under ran
  have loc := (identity.current parent.entry visited).1
  have covered := calls pc loc _ _ _ _ _ _ call
  have name : worker.decl.name = nm := by simpa using List.find?_some lookup
  rw [←name] at call covered
  exact ⟨covered,actual,identity.arguments parent.entry visited call prepared⟩

theorem Program.frame (active : cert.Active q start) (trace : Provider.History p policy (mode.grant p) q start pc s) :
    AtFrame (usingFormals seeds q) pc s := by
  obtain ⟨seen,_⟩ := cert.bodies _ active.inside _ active.found
  exact seen.requested active.entry (under trace)

variable (entry : p.findProc? root = some q)
include entry cert

theorem Program.saved (path : Provider.SavedPath p policy (mode.grant p) q initial worker start stack) :
    cert.Active worker start := by
  induction path with
  | root => exact cert.enter entry
  | push _ visit site prep found _ ih => exact cert.call ih visit site prep found

theorem Program.current (state : Provider.Current p policy (mode.grant p) q initial f stack) :
    AtFrame (usingFormals seeds f.proc) f.pc f.slots := by
  obtain ⟨_,path,trace⟩ := state
  exact cert.frame (cert.saved entry path) trace

theorem Program.serial (path : SavedPath p policy q initial worker start stack) :
    cert.Active worker start := by
  induction path with
  | root => exact cert.enter entry
  | push _ visit site prep found ih =>
    exact cert.call ih (Provider.History.lift (supplied := mode.grant p) visit) site prep found

/-- At every finite prefix of the original interpreter, every queried
definition has the word in its allocated home and satisfies the
guards from the actual predecessor. -/
theorem Program.reachable (state : Reachable p policy q args m worker pc s) :
    AtFrame (usingFormals seeds worker) pc s := by
  obtain ⟨_,_,prior,trace⟩ := state.calls
  exact cert.frame (cert.serial entry prior) (Provider.History.lift (supplied := mode.grant p) trace)

end ViveProofs.Optimization.WordFacts.Physical
