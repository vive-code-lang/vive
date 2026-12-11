-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic
import Vive.ControlFlow.Levels

namespace Vive.ControlFlow

/-- A topological order is accepted only if every dependency goes forward. -/
def ordered {α : Type} (edges : List (α × α)) (rank : α → Nat) : Bool :=
  edges.all fun (a,b) => rank a < rank b

@[inline] private def number {α : Type} [BEq α] [Hashable α]
    (v : α) (ids : Std.HashMap α Nat) (graph : Array (List Nat)) :=
  let (known,ids) := ids.getThenInsertIfNew? v graph.size
  match known with
  | some i => (i,ids,graph)
  | none => (graph.size,ids,graph.push [])

/-- Intern endpoints in one pass. For an edge from a to b, a is
    a prerequisite of b. -/
@[nospecialize] private def levels? {α : Type} [BEq α] [Hashable α] (edges : List (α × α)) :
    Option (Std.HashMap α Nat × Array Nat) := do
  let mut ids : Std.HashMap α Nat := {}
  let mut graph := #[]
  for (a,b) in edges do
    let (i,first,rows) := number a ids graph
    let (j,both,rows) := number b first rows
    ids := both
    graph := rows.modify j (i :: ·)
  return (ids,← Levels.solve (fun i => graph[i]!) some graph.size)

def rank? {α : Type} [BEq α] [Hashable α] (edges : List (α × α)) :
    Option {rank : α → Nat // ordered edges rank} := do
  if empty : edges.isEmpty then return ⟨fun _ => 0, by simp [ordered,List.isEmpty_iff.mp empty]⟩
  let (ids,heights) ← levels? edges
  let rank := fun a => heights[ids.getD a heights.size]?.getD 0
  if valid : ordered edges rank then return ⟨rank,valid⟩
  none

end Vive.ControlFlow
