-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Order.Plan

namespace ViveProofs.Scheduling.Admission.Order
open Vive.Core Reference

private abbrev Table := Std.HashMap String (Array Nat)

private def lookup (t : Table) (name : String) (i : Nat) := (t.getD name #[])[i]?.getD 0

private def weight (r : Rank) (slots : Array Nat) : Instr → Nat
  | .ret .. | .fault => 0
  | .jump t => slots[t]?.getD 0
  | .step op yes no =>
    let k := max (slots[yes]?.getD 0) (slots[no]?.getD 0)
    match op with
    | .call name .. => max k (r name 0)
    | .joinStart => k+1
    | _ => k

/-- Backward propagation of the longest path measured in gates.
    For a finite rank, a maximizing simple path visits no more
    instructions than the total size of the selected graph. -/
private def infer (p : Checked) : Rank := Id.run do
  let mut table : Table := {}
  let positions := p.procs.foldl (fun c q => c + q.code.size) 0
  for _ in [:positions] do
    let mut changed := false
    for q in p.procs.reverse do
      let mut slots := table.getD q.decl.name (Array.replicate q.code.size 0)
      for k in [:q.code.size] do
        let i := q.code.size-1-k
        let n := weight (lookup table) slots q.code[i]!
        if n != slots[i]! then
          slots := slots.set! i n
          changed := true
      table := table.insert q.decl.name slots
    if !changed then break
  return lookup table

def validate (p : Checked) : Result (Plan p) := do
  let rank := infer p
  if h : ∀ q ∈ p.procs, ordered rank q then return ⟨rank,h⟩
  throw "the selected gates are not visited along one ordered chain"

end ViveProofs.Scheduling.Admission.Order
