-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Paths
import Vive.Surface.Concurrency.Tail

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

def impossible : Paths := fun _ _ => False

def short (op : Token) := op.text == "&&" || op.text == "||"

/-- The observations in each finite path through an expression.
    Conditions abstract their truth value. Propagation can return
    after evaluating the operand. Implicit runtime refusals and
    faults stop outside this lexical control relation. -/
def ofExpr : Expr → Paths
  | .name .. | .literal .. | .boolean .. => idle
  | .unary _ x | .field x _ => ofExpr x
  | .binary t x y => followed (ofExpr x) (if short t then either idle (ofExpr y) else ofExpr y)
  | .call _ args => sequence (args.attach.toList.map fun ⟨a,_mem⟩ => ofExpr a)
  | .matchValue _ x arms => followed (ofExpr x) (choice (arms.attach.toList.map fun ⟨(_,_,_,e),_mem⟩ => ofExpr e))
  | .index x _ y => followed (ofExpr x) (ofExpr y)
  | .window x _ lo hi => followed (ofExpr x) (followed (ofExpr lo) (ofExpr hi))
  | .propagate _ x => followed (ofExpr x) (either idle return_)
  | .awaitTask _ (.name t) => take t.text
  | .awaitTask .. | .spawn .. => impossible
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have lt := Array.sizeOf_lt_of_mem _mem; simp at lt; omega

theorem call_paths : ofExpr (.call t args) = sequence (args.toList.map ofExpr) := by simp [ofExpr]

theorem match_paths : ofExpr (.matchValue t x arms) = followed (ofExpr x)
    (choice (arms.toList.map (fun a => ofExpr a.2.2.2))) := by
  simp [ofExpr]
  rw [List.attach_map_val (f := fun a : Token × Array Token × Token × Expr => ofExpr a.2.2.2)]

def transfer (t : Token) := if t.text = "continue" then Exit.continue_ else .break_

/-- An inner scope has its own child identities. Count only uses
    of the enclosing scope's observations, and retain the inner
    continuation's exits and the launch-failure path. -/
def ofStmt (st : Stmt) (block : (xs : Array Stmt) → sizeOf xs < sizeOf st → Paths) : Paths :=
  match st with
  | .bind _ _ v | .assign _ v | .assignField _ _ v | .capture _ v | .unpack _ _ v | .usingOwner _ _ v => ofExpr v
  | .ret _ none => return_
  | .ret _ (some v) => followed (ofExpr v) return_
  | .store _ i v => followed (ofExpr i) (ofExpr v)
  | .branch c a b => followed (ofExpr c) (either (block a (by simp; omega)) (block b (by simp; omega)))
  | .matchValue _ x arms =>
    followed (ofExpr x) (choice (arms.attach.toList.map (fun ⟨(_,_,b),mem⟩ =>
      block b (by have lt := Array.sizeOf_lt_of_mem mem; simp at lt ⊢; omega))))
  | .patternBind _ _ x b => followed (ofExpr x) (either idle (block b (by simp; omega)))
  | .loop c b => Loop (ofExpr c) (block b (by simp; omega))
  | .count _ count b => followed (ofExpr count) (Loop idle (block b (by simp; omega)))
  | .transfer t => step [] (transfer t)
  | .taskScope g xs =>
    match Concurrency.readScope "" g xs with
    | .ok ⟨spec,_lt⟩ => enclosed (block spec.tail (by simp; omega))
    | .error _ => impossible

def ofBlock (xs : Array Stmt) : Paths :=
  sequence (xs.attach.toList.map fun ⟨s,_mem⟩ => ofStmt s (fun body _lt => ofBlock body))
termination_by sizeOf xs
decreasing_by exact Nat.lt_trans _lt (Array.sizeOf_lt_of_mem _mem)

abbrev command (s : Stmt) := ofStmt s (fun xs _ => ofBlock xs)

theorem block_paths : ofBlock xs = sequence (xs.toList.map command) := by
  rw [ofBlock]; simp [command]

end ViveProofs.Scheduling.Scope.Usage
