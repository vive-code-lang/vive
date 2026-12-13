-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Collection
import Vive.Compiler.Correspondence.Framed.TaskDuty
import Vive.Compiler.Correspondence.Whole
import Vive.Compiler.ProofReport.Claims

namespace Vive.Compiler.Correspondence.Framed.TaskDuty
open Core
variable {catalog : Catalog} {v : Selection.Validation src linked graph named root}

/-- Recover ticket names in the parent from its lexical declarations.
    Generated dispatchers have no observations of their own. -/
def tickets (m : Whole.Member catalog v) : Result (List String) := do
  let some (.framed s) := m.authored | return []
  if s.enclosing.isSome || !s.body.tokens.any (·.text == "scope") then return []
  let state ← s.elaborate m.actual.decl.origin
  return state.observations.values.map (·.ticket)

def place (q : CheckedProc) (ticket : String) := q.decl.slots.findIdx? (·.name == ticket)

structure Binding (g : Checked) (q : CheckedProc) where
  ticket : String
  slot : Nat
  located : place q ticket = some slot
  settled : Settled slot g q

private def binding (g : Checked) (q : CheckedProc) (ticket : String) :
    Result {b : Binding g q // b.ticket = ticket} :=
  match pos : place q ticket with
  | none => .error s!"missing task observation {ticket}"
  | some slot => do return ⟨⟨ticket,slot,pos,(← certify slot g q).down⟩,rfl⟩

structure Worker (catalog : Catalog) (v : Selection.Validation src linked graph named root) where
  parent : Whole.Member catalog v
  bindings : List (Binding graph parent.actual)
  all : tickets parent = .ok (bindings.map Binding.ticket)

private def worker (m : Whole.Member catalog v) : Result {w : Worker catalog v // w.parent = m} :=
  match sites : tickets m with
  | .error e => .error e
  | .ok names => do
    let table ← Certification.inventory (binding graph m.actual) names
    return ⟨⟨m,table.val,by rw [table.property,sites]⟩,rfl⟩

theorem Worker.bound (w : Worker catalog v) (found : tickets w.parent = .ok names) (mem : ticket ∈ names) :
    ∃ slot, place w.parent.actual ticket = some slot ∧ Settled slot graph w.parent.actual := by
  rw [Except.ok.inj (found.symm.trans w.all)] at mem
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨_,b.located,b.settled⟩

def inventory (c : Whole.Certificate catalog v) :
    Result {rows : List (Worker catalog v) // rows.map Worker.parent = c.members} :=
  Certification.inventory worker c.members

def report (c : Whole.Certificate catalog v) : List (String × JsonOutput.Value) :=
  match inventory c with
  | .error why => [("sourceTaskObservations",ProofReport.unsupported graph root none why)]
  | .ok rows =>
    let count := (rows.val.map (·.bindings.length)).sum
    if count == 0 then [] else
    let names := ["Worker.bound","recorded","marked_success","Settled.once"]
    let proof := ProofReport.proved (names.map ("Vive.Compiler.Correspondence.Framed.TaskDuty." ++ ·))
      ["On every ordinary returning Reference history of a parent, each issued ticket is consumed exactly once. Repeated visits to a binding alternate issuance and consumption"]
      ["Ticket names from the retained lexical parent and the selected graph’s slots. Issuance and consumption are the successful empty pack and unpack of that slot",
       "This check covers directly declared parents. It makes no claim about termination, native scheduling or the values a worker returns"]
    [("sourceTaskObservations",ProofReport.counted proof [("sites",JsonOutput.encode count)])]

end Vive.Compiler.Correspondence.Framed.TaskDuty
