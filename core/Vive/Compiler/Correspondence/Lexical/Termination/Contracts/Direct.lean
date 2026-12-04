-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Scalar

/-! A labelled transfer can publish a packet through its terminal
    selector. Check that the segment has no earlier propagation
    that would publish outside that selector. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Contracts
def Ordinary : Computation α → Prop
  | .done _ => True
  | .early _ => False
  | .ask _ _ k => ∀ v, Ordinary (k v)

theorem Ordinary.excludes (h : Ordinary a) (run : a.Early tr out) : False := by
  induction run with
  | here => exact h
  | ask _ ih => exact ih (h _)

theorem Ordinary.done : Ordinary (.done x) := True.intro
theorem Ordinary.bind (a : Ordinary x) (b : ∀ y, Ordinary (k y)) : Ordinary (x.bind k) := by
  induction x with
  | done => apply b
  | early => exact a
  | ask _ _ _ ih => exact fun z => ih z (a z)

theorem Ordinary.next (a : Ordinary x) (b : ∀ y, Ordinary (k y)) : Ordinary (x.thenSome k) :=
  a.bind (fun v => by cases v <;> first | exact .done | apply b)

theorem Ordinary.word (a : Ordinary x) : Ordinary x.asWord := a.bind (fun _ => .done)

mutual
def direct : Scalar → Bool
  | .lit _ | .var _ | .refuse => true
  | .project _ e | .restrict _ e => direct e
  | .invoke _ xs | .variant _ _ xs | .form _ xs | .tuple xs => simultaneous xs
  | .binary _ x y _ | .compare _ x y _ | .wordOp _ x y | .withVar _ x y | .isolated x y => direct x && direct y
  | .choose x y z | .recover _ x y z => direct x && direct y && direct z
  | _ => false

def simultaneous : List Scalar → Bool
  | [] => true
  | x::xs => direct x && simultaneous xs
end

mutual
theorem ordinary (e : Scalar) (s : Scope) (ok : direct e) : Ordinary (e.value s) := by
  cases e <;> simp only [direct,Bool.and_eq_true] at ok <;> try contradiction
  all_goals simp only [Scalar.value]
  case lit | var | refuse => exact .done
  case project _ x | restrict _ x => exact (ordinary x s ok).next (fun _ => .done)
  case invoke _ xs => exact (several xs s ok).next (fun _ _ => .done)
  case tuple xs => exact several xs s ok
  case variant _ _ xs | form _ xs => exact (several xs s ok).next (fun _ => .done)
  case binary _ x y _ | compare _ x y _ | wordOp _ x y =>
    exact (ordinary x s ok.1).word.next fun _ => (ordinary y s ok.2).word.next fun _ => .done
  case withVar _ x y | isolated x y => exact (ordinary x s ok.1).next fun _ => ordinary y _ ok.2
  case choose x y z =>
    refine (ordinary x s ok.1.1).word.next fun w => ?_
    split <;> first | exact ordinary y s ok.1.2 | exact ordinary z s ok.2
  case recover _ x y z =>
    refine (ordinary x s ok.1.1).bind fun w => ?_
    cases w
    · exact ordinary z s ok.2
    · exact ordinary y _ ok.1.2

theorem several (xs : List Scalar) (s : Scope) (ok : simultaneous xs) : Ordinary (Scalar.operands s xs) := by
  cases xs <;> simp only [simultaneous,Bool.and_eq_true] at ok <;> simp only [Scalar.operands]
  · exact .done
  · rename_i x es
    exact (ordinary x s ok.1).next fun _ => (several es s ok.2).next fun _ => .done
end

end Contracts

end Termination

end Vive.Compiler.Correspondence.Lexical
