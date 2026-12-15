-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Collection
import Vive.Compiler.Correspondence.Framed.TaskDuty
import Vive.Compiler.Correspondence.Whole
import Vive.Compiler.ProofReport.Claims

namespace Vive.Compiler.Correspondence.Framed.TaskDuty
open Core
variable {catalog : Catalog} {v : Selection.Validation src linked graph named root}

/-- Recover tickets and result names in the parent from its lexical declarations.
    Generated dispatchers have no observations of their own. -/
def tickets (m : Whole.Member catalog v) : Result (List Surface.Frame.Observation) :=
  match h : m.authored with
  | none => .ok []
  | some s =>
    if m.proc.decl.locals.isEmpty || !s.body.tokens.any (·.text == "scope") then .ok [] else
    let source := m.source.trans (congrArg Except.ok h)
    let body := Whole.reads catalog named m.proc.decl.name m.actual.decl.origin s source
    body.observed.val.get.map (·.tasks)

/-- Nominate the call before the empty pack. An unreachable call can
    become a fault, so stop at jumps, faults and returns. The flow
    check pairs the actual reply and ticket on returning paths. -/
private def producer? (q : CheckedProc) (slot : Nat) : Option (String × List Nat) := Id.run do
  let mut last := none
  for inst in q.code do
    match inst with
    | .step (.call name _ args _) _ _ => last := some (name,args)
    | .step (.pack i []) _ _ => if slot == i then return last
    | .step .. => pure ()
    | _ => last := none
  return none

def place (parent q : CheckedProc) (task : Surface.Frame.Observation) : Option Ticket := do
  let slots := q.decl.slots
  let find name := slots.findIdx? (·.name == name)
  let sender := (parent.decl.slots.findIdx? (·.name == task.ticket)).bind (producer? parent)
  return ⟨← find task.ticket,← task.results.mapM find,sender⟩

def generated (m : Whole.Member catalog v) (target : Proc) :=
  (m.authored.bind (·.declaration.procedure)).any fun parent =>
    let stem := Surface.Frame.workerPrefix .task (Source.Targets.name parent.name)
    target.name.startsWith stem || (target.sourceName.splitOn stem).length > 1

structure Binding (m : Whole.Member catalog v) where
  task : Surface.Frame.Observation
  places : Ticket
  located : place m.proc m.actual task = some places
  settled : Settled (generated m) places graph m.actual

private def binding (m : Whole.Member catalog v) (task : Surface.Frame.Observation) :
    Result {b : Binding m // b.task = task} :=
  match pos : place m.proc m.actual task with
  | none => .error s!"missing place for task observation {task.ticket}"
  | some places => do
    let ready ← certify (generated m) places graph m.actual
    return ⟨⟨task,places,pos,ready.down⟩,rfl⟩

structure Worker (catalog : Catalog) (v : Selection.Validation src linked graph named root) where
  parent : Whole.Member catalog v
  bindings : List (Binding parent)
  all : tickets parent = .ok (bindings.map Binding.task)

private def worker (m : Whole.Member catalog v) : Result {w : Worker catalog v // w.parent = m} :=
  match sites : tickets m with
  | .error e => .error e
  | .ok tasks => do
    let table ← Certification.inventory (binding m) tasks
    return ⟨⟨m,table.val,by rw [table.property,sites]⟩,rfl⟩

theorem Worker.bound (w : Worker catalog v) (found : tickets w.parent = .ok tasks) (mem : task ∈ tasks) :
    ∃ row, place w.parent.proc w.parent.actual task = some row ∧ Settled (generated w.parent) row graph w.parent.actual := by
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
    let names := ["Worker.bound","recorded","marked_success","Settled.origin","Settled.once","Relay.Trail.values"]
    let proof := ProofReport.proved (names.map ("Vive.Compiler.Correspondence.Framed.TaskDuty." ++ ·))
      ["On every ordinary returning Reference history of a parent, each issued ticket matches a successful dispatcher reply and exactly one consumption. Each result slot has the same value or read error at all three events. For a ticket with results, the ordered slots come from one worker’s declared fresh success outputs. Each intervening call receives the inputs prepared from its dispatcher’s entry frame"]
      ["Ticket, result names and preceding call from the retained lexical parent. With the declared frame width, each result receives the returned slot at its last argument position. No argument for that result is a window",
       "The calls carrying the results identify the worker. Lexical capture identity, denial causes, referenced memory, termination and native scheduling are outside this claim"]
    [("sourceTaskObservations",ProofReport.counted proof [("sites",JsonOutput.encode count)])]

end Vive.Compiler.Correspondence.Framed.TaskDuty
