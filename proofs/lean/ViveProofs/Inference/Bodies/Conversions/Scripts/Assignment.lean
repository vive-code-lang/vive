-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Scripts.Compose
import ViveProofs.Inference.Bodies.Conversions.Scripts.Syntax

/-! A replacement expects the type of its existing
    destination. Suggestions belong to the right
    operand and precede the assignability demand. -/
namespace ViveProofs.Inference.Bodies.Conversions.Scripts
open Vive.Surface Vive.Surface.Elaboration Unification

open Bodies.Blocks (Config config action observe output)


open Blocks (NoRecords assignUse)
open Blocks.Assign (value committed resolved resolved_spec source start replace destination assign_eq)

def checked (dest : Targets) (c : Config) (n : Token) (e : Expr) : Policy (World × Ty) Bool :=
  fun g out ds => ∃ xs, Value dest c.path g.1 e g.2 out.2 xs ∧ out.1 = false ∧ ds = xs ++ [assignUse c n g.2]

private theorem assigned (r : Reads lang e) (ctx : Input lang q) (nr : NoRecords q.env) (bound : l.var < q.store.size) :
    Describes (unchanged Bool) q (against q l.var) (checked lang.target (config q) n e) (value n e l open_ q) := by
  have val := r.checked q _ ctx bound
  let next : Rule ((World × Ty) × Ty) Bool := fun g => committed (config q) n g.1
  have result := Describes.follow (next := Blocks.Assign.resolved n e l open_) (right := unchanged Bool) (after := next)
    (ctx.capturesType bound) val (by
      intro v z _ _ used
      have end_ := resolved_spec (n := n) (e := e) (l := l) (open_ := open_) (rhs := v) used.move.ready
        (used.move.env.symm ▸ nr) (Nat.lt_of_lt_of_le bound used.move.size)
      rw [stable used.move] at end_
      exact end_.congr (by simp [against,next,used.move.world,extended]))
  exact result.congr (by
    simp [follow,expected,spec,committed,checked,next,config,and_assoc]
    intro σ hs ds
    exact ⟨fun ⟨_,xs,ok,eq,uses⟩ => ⟨xs,eq ▸ ok,uses⟩,fun ⟨xs,ok,uses⟩ => ⟨_,xs,ok,rfl,uses⟩⟩)

private theorem assignment_value (r : Reads lang e) (ctx : Input lang q) (nr : NoRecords q.env) (bound : l.var < q.store.size) :
    Describes (unchanged Bool) q (against q l.var) (checked lang.target (config q) n e) (source n e l q) := by
  obtain ⟨z,b,eq,_,h,keep⟩ := start ctx.ready n e l
  rw [eq]
  have result := assigned (n := n) (open_ := b) r (ctx.after (erased h)) (h.same.env.symm ▸ nr)
    (Nat.lt_of_lt_of_le bound h.size)
  rw [Blocks.stable h.same,(erased h).against] at result
  exact result.enter h keep

private def lookupRule (n : Token) : Rule World Ty := fun w => Rule.local n.text w.locals
private def write_ (dest : Targets) (cfg : Config) (n : Token) (e : Expr) :=
  proceed (lookupRule n) (fun g out ds => g.1.indices n.text = false ∧ checked dest cfg n e g out ds)

private theorem assigns (r : Reads lang e) (ctx : Input lang q) (nr : NoRecords q.env) :
    Describes (unchanged Bool) q (world q) (write_ lang.target (config q) n e) (action (.assign n e) lead q) := by
  rw [assign_eq,write_,←plain_chain]
  have fst : Defines localRead q (world q) (lookupRule n) (lookup n q) :=
    (lookup_defines ctx.ready n).congr fun _ _ _ => Iff.rfl
  refine Describes.bind_run (next := replace n e) ctx.captures (lift fst) ?_
  intro l z _ _ ok next_
  have loc := destination ctx.ready ok
  have index (σ) : (world q σ).indices n.text = l.countIndex := by simp [world,loc]
  cases idx : l.countIndex with
  | true =>
    have err_ : ∃ msg, replace n e l z = .error msg z := by simp [replace,idx]; exact ⟨_,rfl⟩
    obtain ⟨_,err⟩ := err_
    rw [err]
    intro σ t ds _ typed
    simpa [extended,index,idx] using typed.1
  | false =>
    simp only [replace,idx,Bool.false_eq_true,↓reduceIte,pure_bind]
    have rhs := assignment_value (n := n) (l := l) r (ctx.after next_.move) (next_.move.env.symm ▸ nr) next_.bound
    rw [stable next_.move] at rhs
    exact rhs.congr (by simp [extended,localRead,index,idx,against,next_.move.world])

theorem writes (r : Reads lang e) (ctx : Input lang q) (nr : NoRecords q.env) :
    Tracks q (world q) (step lang.target (config q) (.assign n e)) (action (.assign n e) lead) := by
  apply (retains_world ctx (assigns r ctx nr)).congr
  intro σ ⟨⟨b,w⟩,hs⟩ ds
  rw [assignment_iff]
  constructor
  · rintro ⟨⟨t,_,_,⟨hit,rfl⟩,⟨free,xs,src,eq,us⟩,rfl⟩,frame_⟩
    exact ⟨t,xs,src,hit,free,Prod.ext eq frame_,us⟩
  · rintro ⟨t,xs,src,hit,free,eq,us⟩
    exact ⟨⟨t,[],ds,⟨hit,rfl⟩,⟨free,xs,src,(Prod.mk.inj eq).1,us⟩,rfl⟩,(Prod.mk.inj eq).2⟩

end ViveProofs.Inference.Bodies.Conversions.Scripts
