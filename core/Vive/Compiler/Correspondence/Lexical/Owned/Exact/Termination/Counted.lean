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

def order (i : Nat) := Test.mk .le (.input i) (Cursor.advance (.input i))

def increment (i : Nat) (facts : Facts) := upper i facts || (order i).known facts == some true

theorem increasing (seen : increment i facts) (truth : Holds env facts) :
    ∃ a n : UInt64, env.initial[i]! = some (.word a) ∧ a < n := by
  rcases Bool.or_eq_true_iff.mp seen with test | test
  · exact within test truth
  have checked := Test.known_sound truth (eq_of_beq test)
  obtain ⟨a,left,tail⟩ := Option.bind_eq_some.mp checked
  obtain ⟨b,right,le⟩ := Option.bind_eq_some.mp tail
  have input : Atom.value env (.input i) = some (.word a) := by
    simp only [order,Atom.word?] at left
    split at left <;> cases left
    assumption
  have next : Atom.value env (Cursor.advance (.input i)) = some (.word (a+1)) := Atom.binary_value input rfl
  have b_eq : a+1 = b := by simpa [order,Atom.word?,next] using right
  have lower := UInt64.le_iff_toNat_le.mp (show a ≤ b from of_decide_eq_true (Option.some.inj le))
  have plus : b.toNat = (a.toNat+1) % 2^64 := by rw [←b_eq,UInt64.toNat_add]; rfl
  refine ⟨a,b,input,UInt64.lt_iff_toNat_lt.mpr ?_⟩
  have := UInt64.toNat_lt a
  omega

def counted (i : Nat) : Transfer permit (decreases (remaining i)) := fun k bs => do
  if good : increment i k.words.tests ∧ Owned.Results.slot (nextBindings bs) i = Cursor.advance (.input i) then
    return ⟨by
      intro env proof
      obtain ⟨a,n,before,lt⟩ := increasing good.1 proof.words.now.2
      obtain ⟨after_,nat⟩ := Cursor.advance_exact (idx := .input i) before lt
      simp only [decreases,remaining,before,←Owned.Results.slot_value,good.2,after_,nat]
      have := UInt64.toNat_lt a
      omega⟩
  throw "unranked restoration"

def rank {score : Slots → Nat} (f : Attempt permit body) (test : Transfer permit (decreases score)) : UniformCheck permit body := do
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
