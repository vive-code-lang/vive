-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Program
import Vive.Core.Reference.Provider.Execution

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Reference
variable {p : Checked} {seeds : Seeds} {root : String} {q worker : CheckedProc} {start s : Slots}
variable {mode : Mode} {peers : Bool} (cert : Program p root seeds mode peers)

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

private theorem Paths.launched {c : Context} (path : Paths c) (mem : pc ∈ path.live)
    (how : Started peers c.p pc i) : i ∈ path.live := by
  rcases how with rfl | ⟨_,launch⟩
  · exact mem
  cases launch with
  | current => exact mem
  | sibling site =>
    apply path.closed pc mem (i,Exit.success)
    rw [SSA.fetch] at site
    obtain ⟨s,found,inst⟩ := Option.map_eq_some.mp site
    simp [arcs,found,inst,successors,SSA.successors,Instr.edges]

theorem Program.launch (parent : cert.Active q start) (ran : Provider.History p policy (mode.grant p) q start pc s)
    (how : Started peers q pc i) (call : q.code[i]? = some (.step (.call nm ts ids windows) y n))
    (prepared : prepareCall s ids windows = .ok (some (values,parents)))
    (lookup : p.procs.find? (·.decl.name == nm) = some worker) :
    cert.Active worker (entrySlots worker values) := by
  have actual : p.findProc? worker.decl.name = some worker := by
    rw [Checked.findProc?_eq,show worker.decl.name = nm by simpa using List.find?_some lookup]
    exact lookup
  obtain ⟨identity,calls⟩ := cert.bodies _ parent.inside q parent.found
  have visited := under ran
  have loc := (identity.toIdentity.current parent.entry visited).1
  have covered := calls i (identity.path.launched loc how) _ _ _ _ _ _ call
  have name : worker.decl.name = nm := by simpa using List.find?_some lookup
  rw [←name] at call covered
  have extras := identity.provides parent.entry ran visited
  exact ⟨covered,actual,arguments (identity.toIdentity.requested parent.entry visited) extras how call prepared⟩

theorem Program.call (parent : cert.Active q start) (ran : Provider.History p policy (mode.grant p) q start pc s)
    (call : q.code[pc]? = some (.step (.call nm ts ids windows) y n))
    (prepared : prepareCall s ids windows = .ok (some (values,parents)))
    (lookup : p.procs.find? (·.decl.name == nm) = some worker) :
    cert.Active worker (entrySlots worker values) :=
  cert.launch parent ran (.inl rfl) call prepared lookup

theorem Program.frame (active : cert.Active q start) (trace : Provider.History p policy (mode.grant p) q start pc s) :
    AtFrame (usingFormals seeds q) pc s := by
  obtain ⟨seen,_⟩ := cert.bodies _ active.inside _ active.found
  exact seen.toIdentity.requested active.entry (under trace)

variable (entry : p.findProc? root = some q)
include entry cert

theorem Program.saved (path : Provider.SavedPath p policy (mode.grant p) q initial worker start stack) :
    cert.Active worker start := by
  induction path with
  | root => exact cert.enter entry
  | push _ visit site prep found _ ih => exact cert.call ih visit site prep found

theorem Program.arrived (yes : peers = true) (path : Provider.Arrival p policy (mode.grant p) q initial worker start) :
    cert.Active worker start := by
  induction path with
  | root => exact cert.enter entry
  | called _ visit pos site prep found ih => exact cert.launch ih visit (.inr ⟨yes,pos⟩) site prep found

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
