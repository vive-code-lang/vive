-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Reduce
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Boolean
import Vive.Compiler.Correspondence.Lexical.Owned.Results.HostValues.Projection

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

private def admitted (fs : Marked.Facts) (d : Domain) : Atom → Bool
  | .literal w => decide (d.contains w)
  | term => defined fs term && decide (Covers fs d term)

private theorem accepts (prior : Marked.Holds env fs) (ok : admitted fs d t) :
    (Kind.word d).holds owner (Atom.value env t) := by
  unfold admitted at ok
  split at ok
  · exact ⟨_,rfl,of_decide_eq_true ok⟩
  · obtain ⟨yes,within⟩ := Bool.and_eq_true_iff.mp ok
    exact bounds prior yes (of_decide_eq_true within)

private def primitiveLane (facts : Clause Atom) (tests : Marked.Facts) (f : Fact Atom) : Bool :=
  decide (f ∈ facts) || match f.kind with
    | .word d => admitted tests d f.term
    | .packed n => decide (extent facts tests f.term = .fields n)
    | .vacant => decide (f.term = .vacant)
    | _ => false

private theorem primitiveChecked (path : Marked.Holds env tests) (seen : Clause.holds facts owner (Atom.value env))
    (found : primitiveLane facts tests f) : Fact.holds f owner (Atom.value env) := by
  obtain ⟨v,k⟩ := f
  rcases Bool.or_eq_true_iff.mp found with h | h
  · exact seen _ (of_decide_eq_true h)
  · cases k <;> try contradiction
    case word => exact accepts path h
    case packed n =>
      have eq : extent facts tests v = .fields n := of_decide_eq_true h
      have val := describes (t := v) path seen
      rw [eq] at val
      exact val
    case vacant =>
      have eq : v = .vacant := of_decide_eq_true h
      cases eq; rfl

private def atomic (facts : Clause Atom) (tests : Marked.Facts) (f : Fact Atom) :=
  primitiveLane facts tests f || (HostValues.infer facts tests f).isSome

private theorem atomic_holds (path : Marked.Holds env tests) (seen : Clause.holds facts owner (Atom.value env))
    (found : atomic facts tests f) : Fact.holds f owner (Atom.value env) := by
  rcases Bool.or_eq_true_iff.mp found with left | right
  · exact primitiveChecked path seen left
  · exact HostValues.infer_sound right seen path

private def booleanLane (facts : Clause Atom) (tests : Marked.Facts) : Fact Atom → Bool
  | ⟨.binary op x y,.word d⟩ =>
    decide (BooleanTable op d) && atomic facts tests ⟨x,.word .boolean⟩ && atomic facts tests ⟨y,.word .boolean⟩
  | _ => false

private theorem boolean_holds (path : Marked.Holds env tests) (seen : Clause.holds facts owner (Atom.value env))
    (found : booleanLane facts tests f) : Fact.holds f owner (Atom.value env) := by
  unfold booleanLane at found
  split at found <;> try contradiction
  obtain ⟨h,y⟩ := Bool.and_eq_true_iff.mp found
  obtain ⟨ok,x⟩ := Bool.and_eq_true_iff.mp h
  exact BooleanTable.word (of_decide_eq_true ok) (atomic_holds path seen x) (atomic_holds path seen y)

def testLane (facts : Clause Atom) (tests : Marked.Facts) (f : Fact Atom) :=
  atomic facts tests f || booleanLane facts tests f

private theorem checked (path : Marked.Holds env tests) (seen : Clause.holds facts owner (Atom.value env))
    (found : testLane facts tests f) : Fact.holds f owner (Atom.value env) := by
  rcases Bool.or_eq_true_iff.mp found with left | right
  · exact atomic_holds path seen left
  · exact boolean_holds path seen right

def direct (facts : Clause Atom) (tests : Marked.Facts) (f : Fact Atom) :=
  testLane facts tests ⟨simplify facts tests f.term,f.kind⟩

theorem direct_holds (path : Marked.Holds env tests) (seen : Clause.holds facts owner (Atom.value env))
    (found : direct facts tests f) : Fact.holds f owner (Atom.value env) := by
  have ok := checked path seen found
  simpa only [Fact.holds,simplified seen path] using ok

def someRow (facts : Clause Atom) (tests : Marked.Facts) (goal : Format Atom) :=
  goal.any (·.all (direct facts tests))

theorem achieved (path : Marked.Holds env tests) (seen : Clause.holds facts owner (Atom.value env))
    (found : someRow facts tests goal) : Format.holds goal owner (Atom.value env) := by
  obtain ⟨r,h,ok⟩ := List.any_eq_true.mp found
  exact ⟨r,h,fun f mem => direct_holds path seen (List.all_eq_true.mp ok f mem)⟩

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
