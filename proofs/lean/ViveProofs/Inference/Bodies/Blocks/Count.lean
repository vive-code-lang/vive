-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Limit
import ViveProofs.Inference.Bodies.Blocks.Index

/-! The count statement contributes a zero-based numeric
    requirement for its endpoint and types every use of
    the bound index at that same endpoint type. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

private def useCount (n : Token) (e : Expr) (xs : Array Stmt) (v : Var) := do
  require (.count n.toSite v)
  stored e
  repeatIndex n xs v

private theorem action_eq (n : Token) (e : Expr) (xs : Array Stmt) (lead : Bool) :
    action (.count n e xs) lead = (endpoint e >>= fun v => useCount n e xs v) := by
  cases e <;> simp only [action,Elaboration.statement,endpoint,useCount,repeatIndex,indexBody,Layer.region,
    bind_assoc,pure_bind,discard_then]
  case name x =>
    apply congrArg (Bind.bind (lookup x))
    funext l
    apply congrArg (Bind.bind (typeOf l.var))
    funext t
    change (if t.any host then _ else _) = _
    by_cases ok : t.any host <;> simp only [ok,Bool.false_eq_true,↓reduceIte,bind_assoc] <;> rfl
  all_goals rfl

private def requirement (c : Config) (n : Token) (xs : Array Stmt) :=
  Rule.prepend (fun g => countUse c n g.2) (counted c n xs)

private theorem uses {n : Token} (ctx : Entry allowed q) (lt : v < q.store.size) (ok : Checked allowed q.env xs) :
    Tracks q (against q v) (requirement (config q) n xs) (useCount n e xs v) := by
  have req := requirement_defines (ctx := against q v) (site := n.toSite) (kind := .count)
    ctx.context.ready lt Prod.snd (fun _ => rfl)
  let next : Rule ((World × Ty) × Unit) (Bool × World) := fun g => counted (config q) n xs g.1
  have all := after_value (then_ := fun _ => stored e >>= fun _ => repeatIndex n xs v)
    (more := next) ((basis allowed).captureType ctx.context lt) req (by
      intro _ z _ made
      let u := {z with stored := z.stored.insert e.site.key}
      have step_ := Change.quiet (z := u) made.state.ready rfl rfl rfl
      have stay := made.state.then step_
      have c := ctx.after stay
      have run := count_body (n := n) c (Nat.lt_of_lt_of_le lt stay.size) (stay.same.env.symm ▸ ok)
      rw [stable stay.same] at run
      exact (run.congr (by simp [against,Basis.withType,basis,same_world stay.same,extended,next])).enter step_.block (fun _ m => m))
  exact all.congr (by simp [Rule.then,Rule.emit,requirement,Rule.prepend,next,countUse,config,Basis.withType,basis,against,and_comm])

theorem count_iff (n : Token) (e : Expr) (xs : Array Stmt) :
    step c (.count n e xs) = (typing e c.path).then (requirement c n xs) := by
  funext w ⟨flag,z⟩ ds
  apply propext
  constructor
  · intro h
    cases h with
    | count v b => exact ⟨_,_,_,v,⟨_,rfl,⟨_,_,b⟩,rfl⟩,rfl⟩
  · rintro ⟨_,_,_,v,⟨_,rfl,⟨_,_,b⟩,eq⟩,rfl⟩
    cases eq
    exact .count v b

theorem counts (ctx : Entry allowed q) (form : Term allowed e) (ok : Checked allowed q.env xs) :
    Tracks q (world q) (step (config q) (.count n e xs)) (action (.count n e xs) lead) := by
  rw [action_eq,count_iff]
  refine after_value ctx.context.captures (read_end ctx.context form) ?_
  intro v z _ built
  have b := uses (n := n) (e := e) (ctx.after built.state) built.result (built.state.same.env.symm ▸ ok)
  rw [stable built.state.same] at b
  exact b.congr (by simp [against,extended,variableRead,same_world built.state.same])

end ViveProofs.Inference.Bodies.Blocks
