-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Aliases

/-! An assignment to a visible temporary records its equation
    when the operands are available and survive the assignment.
    At a join only equations common to the incoming edges remain. -/
namespace Vive.C.Scalar.Motion

abbrev CanRecord (w : Worker) (n : Need) (m : Memo) :=
  (w.vars[w.address m.key]?).map Variable.ty = some .u64 ∧
  ∀ p ∈ sources m.expr, p ∈ n.cells ∧ w.address m.key ≠ w.address p

inductive Binding (w : Worker) (n : Need) : Block → Memo → Prop where
  | write (m : Memo) (next : String) (known : CanRecord w n m) :
      Binding w n (.transfer ⟨[],[m.assign],next⟩) m

def binding (w : Worker) (n : Need) : (b : Block) → Option {m // Binding w n b m}
  | .transfer ⟨[],[.assign (.outer dst) e],next⟩ => do
    let m : Memo := ⟨dst,e,(← Formula.read e).down⟩
    if h : CanRecord w n m then return ⟨m,.write m next h⟩
    none
  | _ => none

def recorded? (w : Worker) (n : Need) (b : Block) := (binding w n b).map Subtype.val

abbrev Unwritten (w : Worker) (b : Block) (m : Memo) :=
  ∀ x ∈ m.cells, Peeling.Stable w.address (w.address x) b

private def incoming (edges : Requests Memo) (target : String) (sent : List Memo) :=
  match edges[target]? with
  | none => edges.insert target sent
  | some prev => edges.insert target (prev.filter (sent.contains ·))

/-- One forward sweep proposes temporary equations inside a loop
    body. The point checker verifies every edge, including edges
    whose textual destination precedes the current statement. -/
def bindings (w : Worker) (owner : String → Option String) (need : String → Need)
    (derive : String → Block → Option Memo) : Requests Memo := Id.run do
  let mut edges : Requests Memo := {}
  for (pc,b) in w.blocks do
    let some stem := owner pc | continue
    let prev := edges.getD pc []
    let old := need pc
    let known := {old with saved := old.saved ++ prev}
    let held := prev.filter fun m => decide (Unwritten w b m)
    let sent := held ++ (derive pc b <|> recorded? w known b).toList
    for q in Peeling.edges b do
      if owner q == some stem then edges := incoming edges q sent
  return edges

end Vive.C.Scalar.Motion
