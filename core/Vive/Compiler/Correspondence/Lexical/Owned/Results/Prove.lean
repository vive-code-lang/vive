-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Reduce

/-!
# Proving one lane from active roles and lexical tests

A lane can follow directly from an earlier declaration. For a
word, its inferred bounds and the comparisons taken on the path
can establish the required domain. A contradictory test excludes
a candidate variant row.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

def Learned (facts : Clause Atom) := facts.flatMap Fact.tests

def Extras (facts : Clause Atom) (tests : Marked.Facts) := tests ++ Learned facts

theorem extras (seen : Clause.holds facts owner (Atom.value env)) (prior : Marked.Holds env tests) :
    Marked.Holds env (Extras facts tests) :=
  List.forall_mem_append.mpr ⟨prior,Clause.known seen⟩

def testLane (facts : Clause Atom) (tests : Marked.Facts) (f : Fact Atom) : Bool :=
  decide (f ∈ facts) || match f.kind with
    | .word d => defined tests f.term && decide (Covers tests d f.term)
    | .packed n => decide (extent facts tests f.term = .fields n)
    | .vacant => decide (f.term = .vacant)
    | _ => false

private theorem checked (path : Marked.Holds env tests) (seen : Clause.holds facts owner (Atom.value env))
    (found : testLane facts tests f) : Fact.holds f owner (Atom.value env) := by
  obtain ⟨v,k⟩ := f
  rcases Bool.or_eq_true_iff.mp found with h | h
  · exact seen _ (of_decide_eq_true h)
  · cases k <;> try contradiction
    case word =>
      obtain ⟨yes,within⟩ := Bool.and_eq_true_iff.mp h
      exact bounds path yes (of_decide_eq_true within)
    case packed n =>
      have eq : extent facts tests v = .fields n := of_decide_eq_true h
      have val := describes (t := v) path seen
      rw [eq] at val
      exact val
    case vacant =>
      have eq : v = .vacant := of_decide_eq_true h
      cases eq; rfl

def direct (facts : Clause Atom) (tests : Marked.Facts) (f : Fact Atom) :=
  testLane facts tests ⟨simplify facts tests f.term,f.kind⟩

theorem direct_holds (path : Marked.Holds env tests) (seen : Clause.holds facts owner (Atom.value env))
    (found : direct facts tests f) : Fact.holds f owner (Atom.value env) := by
  have ok := checked path seen found
  simpa only [Fact.holds,simplified seen path] using ok

def someRow (facts : Clause Atom) (tests : Marked.Facts) (goal : Format Atom) :=
  let knowledge := Extras facts tests
  goal.any (·.all (direct facts knowledge))

theorem achieved (path : Marked.Holds env tests) (seen : Clause.holds facts owner (Atom.value env))
    (found : someRow facts tests goal) : Format.holds goal owner (Atom.value env) := by
  obtain ⟨r,h,ok⟩ := List.any_eq_true.mp found
  exact ⟨r,h,fun f mem => direct_holds (extras seen path) seen (List.all_eq_true.mp ok f mem)⟩

def disagrees (assumptions : Marked.Facts) (test : Test × Bool) := decide (test.1.known assumptions = some (!test.2))

theorem impossible_test (seen : Marked.Holds env given) (test : t.1.value env = some t.2)
    (bad : disagrees given t) : False := by
  have no := Test.known_sound seen (of_decide_eq_true bad)
  rw [test] at no
  cases eq : t.2 <;> simp [eq] at no

def contradicts (facts : Clause Atom) (tests : Marked.Facts) :=
  let marked := Learned facts
  tests.any (disagrees marked)

theorem incompatible (path : Marked.Holds env tests) (seen : Clause.holds facts owner (Atom.value env))
    (bad : contradicts facts tests) : False := by
  obtain ⟨t,mem,excluded⟩ := List.any_eq_true.mp bad
  exact impossible_test (Clause.known seen) (path _ mem) excluded

end Vive.Compiler.Correspondence.Lexical.Owned.Results
