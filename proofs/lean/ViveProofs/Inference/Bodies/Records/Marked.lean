-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Term
import ViveProofs.Inference.Bodies.Blocks.Annotation

/-! The marked expression imposes a declared nominal type
    as an extra equation at the binding. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

open Blocks (Accepts OrdinaryNote read annotation)
def Marked (q : Problem) (ann : Option Token) (e : Expr) : Rule World Ty :=
  fun w t ds => Typed q.env q.path w e t ds ∧ Accepts q.env q.binder? ann t

theorem marked (expr : Term allowed e) (ctx : Context env allowed q) (note : OrdinaryNote q.env ann) :
    Defines variableRead q (world q) (Marked q ann e) (read ann e q) := by
  obtain rfl := ctx.matches_
  cases ann with
  | none =>
    exact (expr.read.value q ctx).congr (by simp [typing,Marked,Accepts,basis])
  | some token =>
    have run : read (some token) e = annotated token >>= expectType e := by
      unfold Blocks.read expected? expectType
      simp [bind_assoc]
    rw [run]
    change Defines _ _ _ _ (EStateM.bind (annotated token) _ q)
    have ty := note token rfl
    rcases annotation ty with ⟨allowed_,ok⟩|⟨absent,_,err⟩
    · rw [EStateM.bind,ok]
      exact (expr.read.expected.ascribed ctx ty).congr (by simp [ascribed,typing,Marked,Accepts,basis,allowed_])
    · rw [EStateM.bind,err]
      intro σ t ds _ h
      exact absent ((h.2 token rfl).1)

end ViveProofs.Inference.Bodies.Records
