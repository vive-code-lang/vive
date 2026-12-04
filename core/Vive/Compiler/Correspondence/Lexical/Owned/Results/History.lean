-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Place

/-!
# Stable lexical expressions after extending the history

An expression referring only to earlier replies has the same
value after appending a new one. A test on such operands can be
retained throughout the rest of a phase.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

def extend (env : Tape) (future : List Exchange) : Tape := ⟨env.initial,env.calls ++ future⟩

@[simp] theorem extend_empty (env : Tape) : extend env [] = env := by simp [extend]

@[simp] theorem extend_after (env : Tape) (r : Exchange) :
    extend (Exact.received env r) tail = extend env (r :: tail) := by simp [extend,Exact.received]

def known (i : Nat) : Atom → Bool
  | .literal _ | .vacant | .emptyRecord | .input _ => true
  | .reply n _ => decide (n < i)
  | .binary _ x y | .consField x y | .division _ x y | .element x y => known i x && known i y
  | .present x | .field x _ | .deref x | .alternative _ x | .reference x | .length x => known i x
  | .window x y z => known i x && known i y && known i z

theorem stable {a : Atom} {env : Tape} (old : known env.calls.length a) :
    a.value (extend env future) = a.value env := by
  induction a with
  | vacant | literal | emptyRecord | input => rfl
  | reply n i => simp [Atom.value,extend,List.getElem?_append_left (of_decide_eq_true old)]
  | binary _ _ _ ih sub | division _ _ _ ih sub | consField _ _ ih sub | element _ _ ih sub =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp old
    simp only [Atom.value,ih left,sub right]
  | deref _ ih | field _ _ ih | present _ ih | alternative _ _ ih | reference _ ih | length _ ih =>
    simp only [Atom.value,ih old]
  | window _ _ _ a b c =>
    simp only [known,Bool.and_eq_true] at old
    simp only [Atom.value,a old.1.1,b old.1.2,c old.2]

def ready (count : Nat) (t : Test) := known count t.lhs && known count t.rhs

theorem stable_test {t : Test} {env : Tape} (ok : ready env.calls.length t) :
    t.value (extend env future) = t.value env := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  simp only [Test.value,Atom.word?,stable left,stable right]

def slot (xs : List Atom) (i : Nat) : Atom := xs[i]?.getD .vacant

theorem slot_value (xs : List Atom) (i : Nat) : (slot xs i).value env = (Exact.capture env xs)[i]! := by
  by_cases ok : i < xs.length
  · rw [getElem!_pos (Exact.capture env xs) i (by simp [Exact.capture,ok])]
    simp [slot,ok,Exact.capture]
  · rw [getElem!_neg (Exact.capture env xs) i (by simp [Exact.capture,ok])]
    simp [slot,getElem?_neg xs i ok,Atom.value]
    rfl

end Vive.Compiler.Correspondence.Lexical.Owned.Results
