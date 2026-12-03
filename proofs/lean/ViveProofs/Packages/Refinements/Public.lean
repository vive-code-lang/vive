-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Refinements.Faults
import ViveProofs.Packages.Refinements.Carriers
import Vive.Compiler.Inspect
import Vive.Core.Reference.Provider.Environment

namespace ViveProofs.Packages.Refinements
open Vive.Core Vive.Compiler.Package

open Reference FrameOccupancy
open Refinement (Contracts)
open Vive.Compiler.Inspect (declarations)

structure Invocation (p : Checked) (rules : Contracts) (name : String) (total : Totals := p.withoutErr) extends Safe p rules total where
  types : Composition.Certificate (declarations p) p name true
  locations : p.procs.all (layout rules)

def Safe.atRoot (cert : Safe p rules total) (name : String) : Except String (Invocation p rules name total) := do
  let types ← (Composition.certifySupplied (declarations p) p name).mapError (fun f => f.procedure ++ ": " ++ f.reason)
  if h : p.procs.all (layout rules) then return ⟨cert,types,h⟩
  throw "a numeric range refers to a position without a live word on that exit"

def certify (p : Checked) (name : String) (rules : Contracts) : Except String (Invocation p rules name) := do
  (← validateSafe p rules).atRoot name

def Host (p : Checked) (rules : Contracts) (total : Totals) (oracle : Provider.Oracle σ) :=
  Provider.Supplies p oracle (Replies rules total) ∧ Provider.Supplies p oracle (Composition.Supply p.records)

theorem Host.closed : Host p rules total (Provider.closed : Provider.Oracle σ) :=
  ⟨Provider.closed_supplies _ _,Provider.closed_supplies _ _⟩

variable {p : Checked} {q : CheckedProc} (cert : Invocation p rules root total) (proc : p.findProc? root = some q)
    (inputs : Composition.Inputs p.records q.decl args) (entry : Valid rules q.decl.name "entry" args)
include cert proc inputs entry

theorem Invocation.call (host : Host p rules total oracle) (state : Provider.Prefix p policy oracle q args m u f stack mem v)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts ids ws) y n))
    (prep : prepareCall f.slots ids ws = .ok (some (xs,parents))) (found : Machine.findProc p name = .ok child) :
    Valid rules name "entry" xs := by
  have member := List.mem_of_find?_eq_some (Checked.findProc?_eq .. ▸ proc)
  obtain ⟨_,body,started,history⟩ := cert.toProgram.prefix_ provided member entry.bounded host.1 state
  have lookup := Provider.resolved found
  have declared := cert.toProgram.entersChild provided history body started site prep lookup
  have layout_ := List.all_eq_true.mp cert.locations child (List.mem_of_find?_eq_some lookup)
  have occupy := cert.types.prepare proc inputs (state.current host.2) site found prep
  rw [←named lookup]
  exact Domain.full (enters.mp declared) layout_ (input occupy)

theorem Invocation.returned (host : Host p rules total oracle)
    (done : Provider.Execution p policy oracle (Machine.frame q args) [] m u (.returned ok slots) mem v) :
    Valid rules q.decl.name (direction ok) slots := by
  have member := List.mem_of_find?_eq_some (Checked.findProc?_eq .. ▸ proc)
  obtain ⟨i,path,ret⟩ := done.history host.2
  have payload := Composition.suppliedReturn cert.types proc inputs path ret
  have value := cert.toProgram.returned provided member entry.bounded host.1 done
  exact Domain.full value (List.all_eq_true.mp cert.locations q member) (output payload)

theorem Invocation.ordinary (selected : Provider.Calls.Selection p root kind) (host : Host p rules total oracle)
    (done : Provider.Execution p policy oracle (Machine.frame q args) [] m u stop mem v) :
    ∃ ok slots, stop = .returned ok slots ∧ Valid rules q.decl.name (direction ok) slots := by
  obtain ⟨ok,slots,rfl,_⟩ := cert.toSafe.ordinary selected proc entry.bounded host.1 done
  exact ⟨ok,slots,rfl,cert.returned proc inputs entry host done⟩

/-- The interpreter's return satisfies the metadata for its actual
exit, including presence of every active constructor payload and the
zero padding required by inactive lanes. -/
theorem Invocation.exec
    (ran : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (.returned ok slots,mem)) :
    Valid rules q.decl.name (direction ok) slots :=
  cert.returned proc inputs entry Host.closed (Provider.Execution.of_exec (host := ()) ran)

end ViveProofs.Packages.Refinements
