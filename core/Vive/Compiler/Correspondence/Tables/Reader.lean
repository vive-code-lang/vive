-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

def certify (pool : Pool) (graph : Checked) (named : Selection.Names) (name : String) :
    Result (Entry pool graph named name) := do
  match found : graph.findProc? name, chosen : Selection.instanceOf named name with
  | some proc,some original =>
    let some source := pool.index.get[original.name]? | throw "missing resolved table declaration"
    if eq : original == ⟨source.symbol,[]⟩ then
      return ⟨source,by rw [chosen,beq_iff_eq.mp eq],proc,found,← check source proc⟩
    else throw "worker is not the selected table declaration"
  | _,_ => throw "missing selected table worker"

def declared (q : CheckedProc) : Bool := q.decl.body[0]?.any (·.literalTable.isSome)

def names (graph : Checked) := (graph.procs.filter declared).map (·.decl.name)

abbrev Item (pool : Pool) (graph : Checked) (named : Selection.Names) :=
  (name : String) × Entry pool graph named name

abbrev Inventory (pool : Pool) (graph : Checked) (named : Selection.Names) :=
  {entries : List (Item pool graph named) // entries.map Sigma.fst = names graph}

private def collect (pool : Pool) (graph : Checked) (named : Selection.Names) : (ns : List String) →
    Result {entries : List (Item pool graph named) // entries.map Sigma.fst = ns}
  | [] => .ok ⟨[],rfl⟩
  | name::ns => do
    let entry ← (certify pool graph named name).mapError (fun e => s!"{name}: {e}")
    let others ← collect pool graph named ns
    return ⟨⟨name,entry⟩::others.val, by simp [others.property]⟩

def inventory (pool : Pool) (graph : Checked) (named : Selection.Names) : Result (Inventory pool graph named) :=
  collect pool graph named (names graph)

/-- A member of the inventory provides the retained source module,
    declaration, selected name and execution certificate for the actual
    definition. Repeated calls to the same worker share this evidence. -/
theorem Inventory.member (complete : Inventory pool graph named) (found : graph.findProc? name = some q)
    (literal : declared q) :
    ∃ source : Definition pool.names pool.modules.get,
      Selection.instanceOf named name = some ⟨source.symbol,[]⟩ ∧ Nonempty (Certificate source.raw q) := by
  have hit := found
  rw [Checked.findProc?_eq] at hit
  have key : q.decl.name = name := by simpa using List.find?_some hit
  have used : name ∈ names graph := List.mem_map.mpr
    ⟨q,List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hit,literal⟩,key⟩
  rw [←complete.property] at used
  obtain ⟨⟨n,entry⟩,_,rfl⟩ := List.mem_map.mp used
  have same := Option.some.inj (entry.found.symm.trans found)
  exact ⟨entry.source,entry.origin,⟨same ▸ entry.checked⟩⟩

end Vive.Compiler.Correspondence.Tables
