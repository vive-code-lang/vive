-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Scripts.Compose
import ViveProofs.Inference.Bodies.Conversions.Scripts.Syntax

/-! A local annotation supplies a type equation to the
    initializer. Subsequent reads see the same cell,
    including all suggestions from the initializer. -/
namespace ViveProofs.Inference.Bodies.Conversions.Scripts
open Vive.Surface Vive.Surface.Elaboration Unification

open Bodies.Blocks (Config config action observe output)


def Marked (dest : Targets) (q : Problem) (ann : Option Token) (e : Expr) : Policy World Ty :=
  fun w t ds => Value dest q.path w e t.1 t.2 ds ∧ Blocks.Accepts q.env q.binder? ann t.1

theorem marked (r : Reads lang e) (ctx : Input lang q) (valid : Blocks.OrdinaryNote q.env ann) :
    Describes variableRead q (world q) (Marked lang.target q ann e) (Blocks.read ann e q) := by
  cases ann with
  | none => exact (r.free q ctx).congr (by simp [spec,Marked,Blocks.Accepts])
  | some token =>
    have run : Blocks.read (some token) e = Elaboration.annotated token >>= expectType e := by
      unfold Blocks.read expected? expectType
      simp [bind_assoc]
    rw [run]
    change Describes _ _ _ _ (EStateM.bind (Elaboration.annotated token) _ q)
    have ty := valid token rfl
    rcases Blocks.annotation ty with ⟨allowed_,ok⟩|⟨absent,_,err⟩
    · rw [EStateM.bind,ok]
      exact (r.checked.ascribed ctx ty).congr (by simp [ascribed,spec,Marked,Blocks.Accepts,allowed_])
    · rw [EStateM.bind,err]
      exact fun _ _ _ _ h => absent ((h.2 token rfl).1)

theorem binds (r : Reads lang e) (ctx : Input lang q) (mark : Blocks.OrdinaryNote q.env ann) :
    Tracks q (world q) (step lang.target (config q) (.bind n ann e)) (action (.bind n ann e) lead) := by
  rw [Blocks.binding]
  have h := after_rule (then_ := Blocks.demand n e) (more := Blocks.recorded (config q) n)
    ctx.captures (marked r ctx mark) (by
      intro v z _ _ made
      have end_ := Blocks.demanded (n := n) (e := e) (ctx.after made.move).base made.bound
      rw [stable made.move] at end_
      exact end_.congr (by simp [extended,variableRead,against,made.move.world]))
  exact h.congr (by simp [binding_iff,follow,Marked,Blocks.recorded,config,and_assoc])

end ViveProofs.Inference.Bodies.Conversions.Scripts
