-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Induction
import Vive.ControlFlow.Layout

/-!
# Checking all successful results

At each loop header, start with candidate assertions from the
declared shapes. Remove assertions that an incoming edge cannot
establish and retry. The number of assertions decreases on each
retry. A successful reader proves the retained assertions on every
edge and the complete result at every successful return.
-/
namespace Vive.Compiler.ValueABI.Results
open Vive.Core
variable {entry : Plan}

private def loops (edges : Array (List Nat)) (l : ControlFlow.Layout edges) : List Nat := Id.run do
  let mut cuts : Std.HashSet Nat := {}
  for pc in l.order do
    for dst in edges[pc]! do
      if l.position dst ≤ l.position pc then cuts := cuts.insert dst
  return l.order.toList.filter cuts.contains

private def weight (hs : List Header) := (hs.map (·.invariant.count)).sum

private def replace (hs : List Header) (pc : Nat) (trial : Invariant) :=
  hs.map fun h => if h.pc == pc then {h with invariant := trial} else h

private def solve (p : Problem entry) (s : Site entry) (hs : List Header) :
    Verdict (PLift (Produces p.graph p.proc p.shape p.base s)) :=
  match p.verify hs s with
  | .ok result => .ok result
  | .error (.failure why) => .error why
  | .error (.refine pc trial) =>
    let next := replace hs pc trial
    if weight next < weight hs then solve p s next
    else .error ⟨pc,"inconsistent incoming frame size at loop header"⟩
termination_by weight hs

private def proposals (p : Problem entry) (inputs : Shape) (pcs : List Nat) : List Header :=
  if pcs.isEmpty then [] else
  let helpers := p.calls.toList.flatMap fun (_,v) => match v with
    | .ok c => [c.layout.inputs,c.layout.output]
    | .error _ => []
  let candidate := Invariant.propose p.proc.decl.slots.length (p.shape::inputs::helpers)
  pcs.map fun pc => ⟨pc,candidate⟩

/-- Control-flow order and predicate candidates guide the search. The
proof follows concrete calls and inductive headers for all budgets. -/
def check (g : Checked) (q : CheckedProc) (shape : Shape) (declared : shape.valid) (base : Nat) (s : Site entry)
    (available : Contracts g := {}) (inputs : Shape := .empty) :
    Verdict (PLift (Produces g q shape base s)) := do
  let edges := q.code.map Instr.successors
  let some order := ControlFlow.reversePostorder? edges | throw ⟨s.pc,"missing worker control-flow layout"⟩
  let p : Problem entry := ⟨g,available,q,shape,declared,base,order.order.toList⟩
  solve p s (proposals p inputs (loops edges order))

end Vive.Compiler.ValueABI.Results
