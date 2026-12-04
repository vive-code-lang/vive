-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Flow
import ViveProofs.Inference.Bodies.Records.Script
import ViveProofs.Inference.Bodies.Records.Marked

/-! A record binding stores the determined nominal
    value and makes its alias available later in
    the procedure. A return uses its declared result. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

open Blocks (Config Tracks config action after_value fixed_world fixed)
open Blocks (OrdinaryNote recorded demanded demand binding returned give)

theorem Form.determines (shape : Form allowed env s) (c : Config) : Determines (step c s) := by
  intro g exit v ds w us p q
  cases shape with
  | ret => exact (congrArg Prod.snd p.2).trans (congrArg Prod.snd q.2).symm
  | binding _ _ anchor =>
    obtain ⟨t,_,l,ha,_,left,_⟩ := p
    obtain ⟨_,_,r,hb,_,right,_⟩ := q
    rw [anchor.unique l r ha hb] at left
    exact (congrArg Prod.snd left).trans (congrArg Prod.snd right).symm

theorem returns (shape : Term allowed e) (start : Entry env allowed q) :
    Tracks q (world q) (step (config q) (.ret site (some e))) (action (.ret site (some e)) lead) := by
  have run : Defines (unchanged Bool) q (world q) (terminal q.result (typing env e q.path))
      (action (.ret site (some e)) lead q) := by
    obtain ⟨z,next,preserve,_,eq⟩ := returned e site lead start.context.ready start.result
    rw [eq]
    have ctx := start.after next (start.context.uniform.after next)
    have done := return_context (site := site) shape.read.expected ctx.context ctx.result ctx.settled
    change Defines _ z (world z) (terminal z.result (typing env e z.path)) (give z.result e site z) at done
    exact (done.congr (by simp [same_world next.same,next.same.result,next.same.path])).enter next preserve
  have kept := fixed_world start.context.basic run
  exact kept.congr (by
    intro σ out ds
    obtain ⟨exit,w⟩ := out
    simp [fixed,terminal,step,typing,config,start.context.matches_,and_assoc,and_comm,and_left_comm])

theorem binds (expr : Term allowed e) (ctx : Context env allowed q) (mark : OrdinaryNote q.env ann) :
    Tracks q (world q) (step (config q) (.bind n ann e)) (action (.bind n ann e) lead) := by
  rw [Blocks.binding]
  have h := after_value (then_ := Blocks.demand n e) (more := recorded (config q) n)
    ctx.captures (marked expr ctx mark) (by
      intro v z cs made
      have end_ := demanded (n := n) (e := e) (ctx.basic.after made.state) made.result
      rw [Blocks.stable made.state.same] at end_
      exact end_.congr (by simp [extended,variableRead,against,same_world made.state.same]))
  exact h.congr (by simp [step,Rule.then,Marked,recorded,config,and_assoc])

theorem Form.action (h : Form allowed env s) (start : Entry env allowed q) :
    Tracks q (world q) (step (config q) s) (Blocks.action s lead) := by
  cases h with
  | ret value => exact returns value start
  | binding value note _ => exact binds value start.context (start.context.matches_.symm ▸ note)

end ViveProofs.Inference.Bodies.Records
