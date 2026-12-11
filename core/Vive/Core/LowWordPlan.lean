-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.LowWord.Rules
import Vive.Core.IR.Program

/-! A private word can use 32-bit storage when every read of that word is
    insensitive to its upper bits. This is a use property, so an intervening
    addition may produce a full word even when a later mask discards it. -/
namespace Vive.Core

/-- A word stored in a private local, beyond the formal arguments. -/
abbrev LocalWord (p : CheckedProc) (i : Nat) : Prop :=
  p.decl.args.length ≤ i ∧ (p.decl.locals[i-p.decl.args.length]?).any (·.ty == .word)

namespace LowWord

def permits (i : Nat) : Op → Bool
  | .set d a => !names i a || d == i
  | .bin f d a b =>
    !(names i a || names i b) || signedLow f || (d == i && modular f) || masked f a b
  | .cmp _ a b => !(names i a || names i b)
  | .len _ src => i != src
  | .byteLoad _ view off _ => i != view && !names i off
  | _ => false

private def observes (slot : Option Nat) : Instr → Bool
  | .step (.bin f d a b) .. =>
    let input := slot.all fun i => names i a || names i b
    input && (signedLow f || (masked f a b && slot.all (· != d)))
  | _ => false

private def recurrence : Instr → Option Nat
  | .step (.bin f d a b) .. =>
    match f with
    | .add | .sub | .mul | .bor => if names d a || names d b then some d else none
    | _ => none
  | _ => none

def accepts (i : Nat) : Instr → Bool
  | .step op .. => permits i op
  | _ => true

private def candidates (p : CheckedProc) : List Nat := Id.run do
  let mut words := []
  for ins in p.code do
    if let some i := recurrence ins then
      if !words.contains i then words := i :: words
  return words

def hasLowRead (p : CheckedProc) := p.code.any (observes none)

def select (p : CheckedProc) : List Nat :=
  if hasLowRead p then (candidates p).filter fun i =>
    decide (LocalWord p i) && p.code.any (observes (some i)) && p.code.all (accepts i)
  else []

end LowWord
end Vive.Core
