-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Scripts.Index

/-! The endpoint precedes the index restriction and
    lexical body in the count loop's ground typing. -/
namespace ViveProofs.Inference.Bodies.Conversions.Scripts
open Vive.Surface Vive.Surface.Elaboration Unification

open Bodies.Blocks (Config config action observe output)


open Blocks (endpoint useCount count_method countUse countScope)

private theorem read_end (ctx : Input lang q) (r : Reads lang e) :
    Describes variableRead q (world q) (spec lang.target e q.path) (endpoint e q) := by
  cases e
  case name n =>
    have k := Blocks.read_end ctx.base (Term.name (name := n))
    exact (lift k).congr (by simp [spec,typing,plain,Conversions.name,Bodies.name_iff])
  all_goals exact r.free q ctx

private def requirement (dest : Targets) (c : Config) (n : Token) (xs : Array Stmt) : Policy (World × Ty) (Bool × World) :=
  fun g out ds => ∃ uses, ds = countUse c n g.2 :: uses ∧ counted dest c n xs g out uses

private theorem uses {n : Token} (ctx : Entry lang q) (lt : v < q.store.size) (ok : Checked lang q.env xs) :
    Tracks q (against q v) (requirement lang.target (config q) n xs) (useCount n e xs v) := by
  have req := requirement_defines (ctx := against q v) (site := n.toSite) (kind := .count)
    ctx.context.ready lt Prod.snd (fun _ => rfl)
  let next : Policy ((World × Ty) × Unit) (Bool × World) := fun g => counted lang.target (config q) n xs g.1
  have all := after_value (then_ := fun _ => stored e >>= fun _ => Blocks.repeatIndex n xs v)
    (more := next) (ctx.context.capturesType lt) (lift req) (by
      intro _ z _ _ made
      let u := {z with stored := z.stored.insert e.site.key}
      have step_ := Change.quiet (z := u) made.move.ready rfl rfl rfl
      have stay := made.move.then (erased step_)
      have c := ctx.after stay
      have run := count_body (n := n) c (Nat.lt_of_lt_of_le lt stay.size) (stay.env.symm ▸ ok)
      rw [stable stay] at run
      exact (run.congr (by simp [against,stay.world,extended,next])).enter step_.block (fun _ m => m))
  rw [plain_chain] at all
  exact all.congr (by simp [proceed,Rule.emit,requirement,next,countUse,config,against,and_comm])

theorem count_iff (n : Token) (e : Expr) (xs : Array Stmt) :
    step dest c (.count n e xs) = chain (spec dest e c.path) (requirement dest c n xs) := by
  funext w ⟨⟨flag,z⟩,hs⟩ ds
  apply propext
  change Step _ _ _ _ flag z hs ds ↔ _
  constructor
  · intro h
    cases h with
    | count v b => exact ⟨_,_,_,_,_,v,⟨_,rfl,⟨_,_,b⟩,rfl⟩,rfl,rfl⟩
  · rintro ⟨_,_,_,_,_,v,⟨_,rfl,⟨_,_,b⟩,eq⟩,rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact .count v b

theorem counts (ctx : Entry lang q) (r : Reads lang e) (ok : Checked lang q.env xs) :
    Tracks q (world q) (step lang.target (config q) (.count n e xs)) (action (.count n e xs) lead) := by
  rw [count_method,count_iff]
  refine after_value ctx.context.captures (read_end ctx.context r) ?_
  intro v z _ _ built
  have b := uses (n := n) (e := e) (ctx.after built.move) built.bound (built.move.env.symm ▸ ok)
  rw [stable built.move] at b
  exact b.congr (by simp [against,extended,variableRead,built.move.world])

end ViveProofs.Inference.Bodies.Conversions.Scripts
