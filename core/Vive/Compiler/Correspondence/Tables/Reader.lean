-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Collection
import Vive.Compiler.Correspondence.Tables.Lookup

/-! Read the retained declaration of each selected literal worker.
    A table certificate is independent of the other worker bodies. -/
namespace Vive.Compiler.Correspondence.Tables
open Core

structure Entry (pool : Pool) (graph : Checked) (named : Selection.Names) (name : String) where
  source : Definition pool.names pool.modules.get
  origin : Selection.instanceOf named name = some ⟨source.symbol,[]⟩
  proc : CheckedProc
  found : graph.findProc? name = some proc
  checked : Certificate source.raw proc

def certify (pool : Pool) (graph : Checked) (named : Selection.Names) (name : String)
    (worker : {i // Selection.instanceOf named name = i} := ⟨_,rfl⟩) : Result (Entry pool graph named name) := do
  match found : graph.findProc? name, worker with
  | some proc,⟨some original,chosen⟩ =>
    let some source := pool.index.get[original.name]? | throw "missing resolved table declaration"
    if eq : original == ⟨source.symbol,[]⟩ then
      return ⟨source,by rw [chosen,beq_iff_eq.mp eq],proc,found,← check source proc⟩
    else throw "worker is not the selected table declaration"
  | _,_ => throw "missing selected table worker"

def declared (q : CheckedProc) : Bool := q.decl.body[0]?.any (·.literalTable.isSome)

def names (graph : Checked) := (graph.procs.filter declared).map (·.decl.name)

/-- Specialization can give a linked table another name. -/
def published (pools : String → Pool) (worker : Option ProcInstance) : Pool :=
  worker.elim {} fun i => pools i.name

abbrev Item (pools : String → Pool) (graph : Checked) (named : Selection.Names) :=
  (name : String) × Entry (published pools (Selection.instanceOf named name)) graph named name

abbrev Inventory (pools : String → Pool) (graph : Checked) (named : Selection.Names) :=
  {entries : List (Item pools graph named) // entries.map Sigma.fst = names graph}

def inventory (pools : String → Pool) (graph : Checked) (named : Selection.Names) : Result (Inventory pools graph named) :=
  Certification.inventory (xs := names graph) fun name => do
    let worker := Selection.instanceOf named name
    let entry ← (certify (published pools worker) graph named name ⟨worker,rfl⟩).mapError (fun e => s!"{name}: {e}")
    return ⟨⟨name,entry⟩,rfl⟩

/-- A member of the inventory provides the retained source module,
    declaration, selected name and execution certificate for the actual
    definition. Repeated calls to the same worker share this evidence. -/
theorem Inventory.member (complete : Inventory pools graph named) (found : graph.findProc? name = some q)
    (literal : declared q) :
    ∃ symbol, Selection.instanceOf named name = some ⟨symbol,[]⟩ ∧
      ∃ source : Definition (pools symbol).names (pools symbol).modules.get,
        source.symbol = symbol ∧ Nonempty (Certificate source.raw q) := by
  have hit := found
  rw [Checked.findProc?_eq] at hit
  have key : q.decl.name = name := by simpa using List.find?_some hit
  have used : name ∈ names graph := List.mem_map.mpr
    ⟨q,List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hit,literal⟩,key⟩
  rw [←complete.property] at used
  obtain ⟨⟨n,entry⟩,_,rfl⟩ := List.mem_map.mp used
  have same := Option.some.inj (entry.found.symm.trans found)
  refine ⟨entry.source.symbol,entry.origin,?_⟩
  have owner : published pools (Selection.instanceOf named n) = pools entry.source.symbol :=
    congrArg (published pools) entry.origin
  rw [←owner]
  exact ⟨entry.source,rfl,⟨same ▸ entry.checked⟩⟩

end Vive.Compiler.Correspondence.Tables
