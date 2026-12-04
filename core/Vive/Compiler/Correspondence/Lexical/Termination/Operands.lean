-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Regions
import Vive.Compiler.Correspondence.Lexical.Sequence

/-! A successful guarded operand has the same packet as its underlying
    expression. Recover the evaluated operands of an arithmetic
    operation and the exact encoded word that the assignment stores. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
def getWord (s : Scope) (n : Binding) := (s.lookup n).bind Packet.one

theorem result (h : (Computation.done x).Run log y) : x = y := by cases h; rfl

theorem known {s : Scope} (hit : s.lookup name = some v) (w : Packet) :
    (s.assign name w).lookup name = some w := by
  induction s with
  | nil => cases hit
  | cons x xs ih =>
    obtain ⟨n,_⟩ := x
    by_cases eq : name = n
    · subst n; simp [Scope.assign,List.lookup]
    · simp [Scope.assign,List.lookup,eq,beq_eq_false_iff_ne.mpr eq] at *
      exact ih hit

def stripped : Scalar → Scalar
  | .restrict _ e => stripped e
  | e => e

theorem unguard {e : Scalar} (h : ((e.restrict d).value s).Run tr (some xs)) : ∃ log, (e.value s).Run log (some xs) := by
  simp only [Scalar.value] at h
  obtain ⟨v,l,_,left,right,_⟩ := (Computation.run_thenSome ..).mp h
  split at right <;> cases right
  exact ⟨l,left⟩

theorem strip {e : Scalar} (h : (e.value s).Run tr (some xs)) : ∃ log, ((stripped e).value s).Run log (some xs) := by
  cases e
  case restrict d v =>
    obtain ⟨_,run⟩ := unguard h
    exact strip (e := v) run
  all_goals exact ⟨_,h⟩

theorem packet {c : Computation (Option Packet)} (run : c.asWord.Run tr (some w)) : ∃ log, c.Run log (some [w]) := by
  obtain ⟨v,_,_,left,right,_⟩ := (Computation.run_bind ..).mp run
  have eq := result right
  rcases v with _|(_|⟨x,_|_⟩) <;> cases eq
  exact ⟨_,left⟩

theorem read_binding {e : Scalar} (look : stripped e = .var n) (h : (e.eval s).Run tr (some v)) : s.lookup n = some [v] := by
  obtain ⟨_,seen⟩ := packet h
  obtain ⟨_,got⟩ := strip seen
  rw [look,Scalar.value] at got
  exact result got

theorem read_literal {e : Scalar} (lit : stripped e = .lit k) (h : (e.eval s).Run tr (some v)) : v = k := by
  obtain ⟨_,seen⟩ := packet h
  obtain ⟨_,got⟩ := strip seen
  rw [lit,Scalar.value] at got
  exact (List.cons.inj (Option.some.inj (result got))).1.symm

theorem arithmetic {a b : Scalar} (run : ((Scalar.binary op a b sign).value s).Run tr (some v)) :
    ∃ l r x y z, (a.eval s).Run l (some x) ∧ (b.eval s).Run r (some y) ∧ operation sign op x y = some z ∧ v = [z] := by
  rw [Scalar.value] at run
  obtain ⟨x,l,_,lhs,rest,_⟩ := (Computation.run_thenSome ..).mp run
  obtain ⟨y,r,_,rhs,calc_,_⟩ := (Computation.run_thenSome ..).mp rest
  have eq : Packet.atom (operation sign op x y) = some v := result calc_
  obtain ⟨z,hit,packet⟩ := Option.map_eq_some'.mp eq
  exact ⟨l,r,x,y,z,lhs,rhs,hit,packet.symm⟩

theorem affine {e a b : Scalar} (op_ : stripped e = .binary op a b sign) (lhs : stripped a = .var n)
    (rhs : stripped b = .lit k) (h : (e.value s).Run tr (some v)) :
    ∃ x y, s.lookup n = some [x] ∧ operation sign op x k = some y ∧ v = [y] := by
  obtain ⟨_,run⟩ := strip h
  rw [op_] at run
  obtain ⟨_,_,x,_,y,left,right,ok,rfl⟩ := arithmetic run
  rw [read_literal rhs right] at ok
  exact ⟨x,y,read_binding lhs left,ok,rfl⟩

end Termination

end Vive.Compiler.Correspondence.Lexical
