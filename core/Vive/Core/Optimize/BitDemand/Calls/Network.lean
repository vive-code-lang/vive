-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Indexed
import Vive.Core.Optimize.Entries
import Vive.Core.Optimize.BitDemand.Proposals

namespace Vive.Core.BitDemand.Calls

abbrev Names := Std.HashMap String (List String)
abbrev Workers := Std.HashMap String CheckedProc
abbrev Members := Std.HashSet String

structure Edges where
  callers : Names := {}
  callees : Names := {}
  exposed : Members := {}

/-- Ordinary direct calls connect workers in both directions. An
external caller or windowed call observes the callee's entire exit. -/
@[inline] def link (workers : Workers) (name : String) (deps : Edges) (ins : Instr) : Edges := match ins with
  | .step (.call callee types _ windows) .. =>
    if !workers.contains callee then deps
    else if workers.contains name && types.isEmpty && windows.isEmpty then
      let callers := deps.callers.alter callee (fun old => some (name :: old.getD []))
      let callees := deps.callees.alter name (fun old => some (callee :: old.getD []))
      {deps with callers,callees}
    else {deps with exposed := deps.exposed.insert callee}
  | _ => deps

def edges (g : Checked) (workers : Workers) (root : String) : Edges :=
  let exposed := Std.HashSet.ofList (g.openEntries root)
  g.procs.foldl (fun deps p => p.code.foldl (link workers p.decl.name) deps) {exposed}

def next (e : Edges) (x : String) := e.callers.getD x [] ++ e.callees.getD x []

instance : Analysis.Reachable.Adjacency Edges String where
  next := next
  keys e := e.callers.keys ++ e.callees.keys
  missing e k absent := by
    simp only [List.mem_append,Std.HashMap.mem_keys,not_or] at absent
    simp [next,Std.HashMap.getD_eq_fallback absent.1,Std.HashMap.getD_eq_fallback absent.2]

structure Network (g : Checked) where
  workers : Workers
  source : workers = candidates g
  graph : Edges
  active : Members
  wide : Members

def starts (workers : Workers) (wide : List CheckedProc) :=
  wide.filterMap fun p => if workers.contains p.decl.name then some p.decl.name else none

/-- The solver visits only components containing a wide load. -/
def network (g : Checked) (root : String) (wide : List CheckedProc) : Network g :=
  let workers := candidates g
  let graph := edges g workers root
  let active := Analysis.Reachable.visit graph {} (starts workers wide)
  ⟨workers,rfl,graph,active,Std.HashSet.ofList (wide.map (·.decl.name))⟩

end Vive.Core.BitDemand.Calls
