-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Extent
import Vive.Compiler.Correspondence.Marked.Product

/-!
# Projecting constructed values

At a stored result, the declared role asks for a field of a
lexically constructed record. Once the record exists, its field
is the original expression used in that position. A reference
constructor similarly exposes its original target.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

def member (facts : Clause Atom) (tests : Marked.Facts) (base : Atom) (i : Nat) :=
  match extent facts tests base with
  | .fields _ => base.member i
  | _ => Atom.field base i

theorem member_val (given : Clause.holds facts owner (Atom.value env)) (prior : Marked.Holds env tests) :
    (member facts tests base i).value env = fieldAt i (Atom.value env base) := by
  unfold member
  cases shape : extent facts tests base <;> try exact field_val base
  have val := describes (t := base) prior given
  rw [shape] at val
  obtain ⟨_,whole,_⟩ := val
  rw [whole]
  exact Atom.member_value whole i

def target : Atom → Atom | .reference v => v | p => .deref p

theorem target_val (t : Atom) : (target t).value env = targetOf (t.value env) := by
  cases t <;> try exact deref_val _
  rename_i v
  simp only [target,Atom.value]
  cases v.value env <;> rfl

def simplify (facts : Clause Atom) (tests : Marked.Facts) : Atom → Atom
  | .field parent i => member facts tests (simplify facts tests parent) i
  | .deref parent => target (simplify facts tests parent)
  | other => other

theorem simplified (given : Clause.holds facts owner (Atom.value env)) (prior : Marked.Holds env tests) :
    (simplify facts tests t).value env = Atom.value env t := by
  induction t with
  | field _ _ ih => simp only [simplify,member_val given prior,ih,field_val]
  | deref _ ih => simp only [simplify,target_val,ih,deref_val]
  | _ => rfl

end Vive.Compiler.Correspondence.Lexical.Owned.Results
