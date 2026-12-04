-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Symbolic.Outputs

/-! A binary operation contributes a term when both operands are
    symbolic words. Successful checked operations share the
    corresponding raw word result in the admitted range. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Symbolic
open Core.IR (Bin WordRelation)

abbrev Operation := UInt64 → UInt64 → Option UInt64

structure Operator (op : Operation) where
  term : Term → Term → Term
  sound : ∀ {v a b z}, op (a.eval v) (b.eval v) = some z → (term a b).eval v = z

def combine (op : Operator f) (a b : Option Term) := do
  return op.term (←a) (←b)

theorem Operator.combined (op : Operator f) (a : Word v l x) (b : Word v r y) (ok : f x y = some z) :
    Word v (combine op l r) z := by
  cases l
  · exact Word.any
  cases r
  · exact Word.any
  exact Word.term (op.sound (by rw [a rfl,b rfl]; exact ok))

abbrev Calculates (e a b : Scalar) (op : Operation) :=
  ∀ {s tr out}, (e.value s).Run tr (some out) →
    ∃ l r x y z, (a.eval s).Run l (some x) ∧ (b.eval s).Run r (some y) ∧ op x y = some z ∧ out = [z]

def binary {e a b} (left : Summary env a) (right : Summary env b) (op : Operator f) (equation : Calculates e a b f) : Summary env e where
  cases_ := follow (readOne left.cases_) fun x =>
    follow (readOne right.cases_) fun y => unit (.atom (combine op x y))
  covers := by
    intro v s tr out scope run
    obtain ⟨l,r,x,y,z,lhs,rhs,ok,rfl⟩ := equation run
    exact (Outputs.word (out := left) scope lhs).follow fun _ a =>
      (Outputs.word (out := right) scope rhs).follow fun _ b => Possible.unit (.cons (op.combined a b ok) .nil)

def atom (f : UInt64 → UInt64 → UInt64) (x y) := some (f x y)

private theorem lifts {a b : Scalar} (f : UInt64 → UInt64 → UInt64)
    (h : ((a.eval s).thenSome fun x => (b.eval s).thenSome fun y => .done (some [f x y])).Run tr (some out)) :
    ∃ l r x y z, (a.eval s).Run l (some x) ∧ (b.eval s).Run r (some y) ∧ atom f x y = some z ∧ out = [z] := by
  obtain ⟨x,l,_,lhs,after_,_⟩ := (Computation.run_thenSome ..).mp h
  obtain ⟨y,r,_,rhs,done,_⟩ := (Computation.run_thenSome ..).mp after_
  exact ⟨_,_,x,y,_,lhs,rhs,rfl,(Option.some.inj (result done)).symm⟩

def relation (k : WordRelation) (a b) := Term.select k a b (.lit 1) (.lit 0)

def relationOp (k : WordRelation) : Operator (atom (comparison false k)) :=
  ⟨relation k,fun h => by simpa [relation,Term.eval,comparison,boolWord,atom] using h⟩

def binOp (k : Bin) : Operator (atom k.eval) :=
  ⟨Term.binary k,fun h => (Term.eval_binary ..).trans (Option.some.inj h)⟩

def compare (k : WordRelation) (a : Summary env x) (b : Summary env y) : Summary env (.compare k x y) :=
  binary a b (relationOp k) (fun run => by rw [Scalar.value] at run; exact lifts (comparison false k) run)

def applyWord (k : Bin) (a : Summary env x) (b : Summary env y) : Summary env (.wordOp k x y) :=
  binary a b (binOp k) (fun run => by rw [Scalar.value] at run; exact lifts k.eval run)

end Symbolic

end Termination

end Vive.Compiler.Correspondence.Lexical
