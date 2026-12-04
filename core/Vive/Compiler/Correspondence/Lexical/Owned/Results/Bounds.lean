-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Place

/-!
# Domain obligations as lexical comparisons

A declared word has the mathematical value in its interval.
Comparisons on the unsigned carrier or the sign-biased word
give its lower and upper bounds. These facts are also available
from earlier declared inputs and responses.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

def ordered (d : Domain) (w : Atom) := (Marked.Domain.mk d.lo d.hi d.signed).operand w

theorem ordered_value (d : Domain) (good : Atom.value env t = some (.word w)) :
    Atom.value env (ordered d t) = some (.word (d.carrier w)) :=
  Marked.Domain.operand_value _ good

def lower (d : Domain) (t : Atom) : Test := ⟨.le,.literal d.lo,ordered d t⟩
def upper (d : Domain) (t : Atom) : Test := ⟨.le,ordered d t,.literal d.hi⟩
def exactTag (d : Domain) (t : Atom) : Test := ⟨.eq,ordered d t,.literal d.lo⟩

theorem low (ok : Atom.value env t = some (.word w)) : (lower d t).value env = some true ↔ d.lo ≤ d.carrier w := by
  simp [lower,Test.value,Atom.word?,ordered_value d ok,Atom.value,Core.IR.Cmp.eval]

theorem high (ok : Atom.value env t = some (.word w)) : (upper d t).value env = some true ↔ d.carrier w ≤ d.hi := by
  simp [upper,Test.value,Atom.word?,ordered_value d ok,Atom.value,Core.IR.Cmp.eval]

theorem tag (ok : Atom.value env t = some (.word w)) : (exactTag d t).value env = some true ↔ d.carrier w = d.lo := by
  simp [exactTag,Test.value,Atom.word?,ordered_value d ok,Atom.value,Core.IR.Cmp.eval]

def comparisons (d : Domain) (t : Atom) : Marked.Facts :=
  (lower d t,true) :: (upper d t,true) :: if d.lo = d.hi then [(exactTag d t,true)] else []

theorem compared (ok : (Kind.word d).holds owner (Atom.value env t)) : Marked.Holds env (comparisons d t) := by
  obtain ⟨w,v,within⟩ := ok
  obtain ⟨lo,hi⟩ := (Domain.between _ _).mp within
  apply Marked.Holds.add _ ((low v).mpr lo)
  apply Marked.Holds.add _ ((high v).mpr hi)
  split
  · rename_i eq
    have same : d.carrier w = d.lo := by
      rw [←eq] at hi
      exact UInt64.toNat_inj.mp (Nat.le_antisymm hi lo)
    exact Marked.Holds.add (by simp [Marked.Holds]) ((tag v).mpr same)
  · simp [Marked.Holds]

def Fact.tests (f : Fact Atom) : Marked.Facts :=
  match f.kind with
  | .word d => comparisons d f.term
  | _ => []

theorem Fact.known (seen : Fact.holds f owner (Atom.value env)) : Marked.Holds env f.tests := by
  obtain ⟨t,s⟩ := f
  cases s <;> first | exact compared seen | simp [Marked.Holds,tests]

theorem Clause.known (valid : Clause.holds fs owner (Atom.value env)) : Marked.Holds env (fs.flatMap Fact.tests) := by
  intro t hit
  obtain ⟨f,mem,h⟩ := List.mem_flatMap.mp hit
  exact Fact.known (valid f mem) _ h

def Learned (facts : Clause Atom) := facts.flatMap Fact.tests

def Extras (facts : Clause Atom) (tests : Marked.Facts) := tests ++ Learned facts

theorem extras (seen : Clause.holds facts owner (Atom.value env)) (prior : Marked.Holds env tests) :
    Marked.Holds env (Extras facts tests) :=
  List.forall_mem_append.mpr ⟨prior,Clause.known seen⟩

def Covers (tests : Marked.Facts) (d : Domain) (t : Atom) :=
  (d.lo = 0 ∨ (lower d t).known tests = some true) ∧ (d.hi = Domain.word.hi ∨ (upper d t).known tests = some true)

instance : Decidable (Covers tests d t) := by unfold Covers; infer_instance

theorem Covers.contains (ok : Atom.value env t = some (.word w)) (valid : Marked.Holds env facts) (within : Covers facts d t) :
    d.contains w := by
  apply (Domain.between _ _).mpr
  constructor
  · rcases within.1 with empty | hit
    · rw [empty]; exact Nat.zero_le _
    · exact (low ok).mp (Test.known_sound valid hit)
  · rcases within.2 with full | hit
    · rw [full]; exact (Domain.between ..).mp (Domain.contains_word (d.carrier w)) |>.2
    · exact (high ok).mp (Test.known_sound valid hit)

end Vive.Compiler.Correspondence.Lexical.Owned.Results
