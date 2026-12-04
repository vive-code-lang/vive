-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination.Inspect
import Vive.Compiler.Correspondence.Marked.Cursor

/-!
# A rank for a retained lexical cursor

A successful strict upper-bound test makes the next unit
increment exact in natural numbers. Distance to the end of
the word domain strictly decreases at restoration, even if
the observed endpoint changes between iterations.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination

open Core Reference Marked Paths
open Vive.Analysis (Infinite)

def remaining (i : Nat) (s : Slots) : Nat :=
  match s[i]! with
  | some (.word n) => 2^64 - n.toNat
  | _ => 0

def upper (i : Nat) (facts : Facts) :=
  facts.any fun (t,b) => decide (t = Test.mk .lt (.input i) t.rhs ∧ b = true)

theorem within (seen : upper i facts) (truth : Holds env facts) :
    ∃ a n : UInt64, env.initial[i]! = some (.word a) ∧ a < n := by
  obtain ⟨⟨t,b⟩,mem,pred⟩ := List.any_eq_true.mp seen
  have selected := truth (t,b) mem
  obtain ⟨shape,yes⟩ := of_decide_eq_true pred
  change t.value env = some b at selected
  rw [shape,yes] at selected
  obtain ⟨a,value,rest⟩ := Option.bind_eq_some.mp selected
  obtain ⟨n,_,order⟩ := Option.bind_eq_some.mp rest
  refine ⟨a,n,?_,of_decide_eq_true (Option.some.inj order)⟩
  simp only [Atom.word?,Atom.value] at value
  split at value <;> cases value
  assumption

def counted (i : Nat) : Transfer (decreases (remaining i)) := fun k bs => do
  if good : upper i k.tests ∧ Owned.Results.slot (nextBindings bs) i = Cursor.advance (.input i) then
    return ⟨by
      intro env proof
      obtain ⟨a,n,before,lt⟩ := within good.1 proof.now.2
      obtain ⟨after_,nat⟩ := Cursor.advance_exact (idx := .input i) before lt
      simp only [decreases,remaining,before,←Owned.Results.slot_value,good.2,after_,nat]
      have := UInt64.toNat_lt a
      omega⟩
  throw "unranked restoration"

def rank {score : Slots → Nat} (f : Attempt permit body) (test : Transfer (decreases score)) : UniformCheck permit body := do
  let ⟨valid⟩ ← f _ test
  return ⟨recurs (fun s => valid (fresh s))⟩

def decideHeader : Header permit := fun width body f => do
  match singular width body f with
  | .ok proof => return proof
  | .error "backedge" =>
    for i in List.range width do
      if let .ok proof := rank f (counted i) then return proof
    throw "unranked loop"
  | .error why => throw why

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination
