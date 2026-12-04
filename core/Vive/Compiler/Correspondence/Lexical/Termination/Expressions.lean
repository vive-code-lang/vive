-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Requests

/-! The scalar dependency list contains every callable name in
    evaluation order. Native replies and primitive requests have
    immediate continuations. Ordinary calls enter independent
    lexical activations. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
mutual
def calls : Scalar → List String
  | .lit _ | .var _ | .refuse => []
  | .restrict _ x | .project _ x | .propagate _ x => calls x
  | .binary _ x y _ | .compare _ x y _ | .wordOp _ x y | .isolated x y |
    .queued _ _ x y | .update _ x y | .withVar _ x y => calls x ++ calls y
  | .choose x y z | .recover _ x y z => calls x ++ calls y ++ calls z
  | .tuple xs | .form _ xs | .variant _ _ xs => operands xs
  | .invoke req xs => operands xs ++ names req

def operands : List Scalar → List String
  | [] => []
  | x::xs => calls x ++ operands xs
end

mutual
theorem value (e : Scalar) (scope : Scope) (h : Covered ok (calls e)) : Knows ok (e.value scope) := by
  cases e <;> simp only [calls,Covered.append] at h <;> simp only [Scalar.value]
  case lit | var | refuse => exact Knows.done
  case restrict _ x | project _ x => exact (value x scope h).thenSome fun _ => Knows.done
  case propagate p x => exact (value x scope h).thenSome (Knows.propagate p)
  case binary _ x y _ | compare _ x y _ | wordOp _ x y =>
    exact (value x scope h.1).asWord.thenSome fun _ => (value y scope h.2).asWord.thenSome fun _ => Knows.done
  case isolated x y | withVar _ x y => exact (value x scope h.1).thenSome fun _ => value y _ h.2
  case queued _ _ x y => exact Knows.queue (value x scope h.1) (value y scope h.2)
  case update _ x y => exact (value x scope h.1).thenSome fun _ => (value y scope h.2).thenSome fun _ => Knows.done
  case choose x y z =>
    refine (value x scope h.1.1).asWord.thenSome fun v => ?_
    split
    · exact value y scope h.1.2
    · exact value z scope h.2
  case recover _ x y z =>
    refine (value x scope h.1.1).bind fun v => ?_
    cases v
    · exact value z scope h.2
    · exact value y _ h.1.2
  case tuple xs => exact values xs scope h
  case form _ xs | variant _ _ xs => exact (values xs scope h).thenSome fun _ => Knows.done
  case invoke _ xs => exact (values xs scope h.1).thenSome fun _ => ⟨h.2,fun _ => Knows.done⟩

theorem values (xs : List Scalar) (scope : Scope) (h : Covered ok (operands xs)) : Knows ok (Scalar.operands scope xs) := by
  cases xs <;> simp only [operands,Covered.append] at h <;> simp only [Scalar.operands]
  · exact Knows.done
  · rename_i e es
    exact (value e scope h.1).thenSome fun _ => (values es scope h.2).thenSome fun _ => Knows.done
end

end Termination

end Vive.Compiler.Correspondence.Lexical
