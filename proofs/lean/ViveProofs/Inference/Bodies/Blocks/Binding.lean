-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Syntax

/-! Binding the generated variable makes every subsequent read use
    that same cell. An annotation contributes an equation, and
    bindability is checked after all demands for the initializer. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

private def save (e : Expr) : Solve Bool := do
  stored e
  return false

private theorem saved (ctx : Context allowed q) : Tracks q (world q) (Rule.value (false,·)) (save e) := by
  let z := {q with stored := q.stored.insert e.site.key}
  exact keep (z := z) ctx rfl (Change.quiet ctx.ready rfl rfl rfl) (fun _ h => h)

private def attached (n : String) : Rule (World × Ty) (Bool × World) :=
  fun g out ds => g.1.introduced n = false ∧ out = (false,install g.1 n g.2) ∧ ds = []

private def create (n : Token) (e : Expr) (v : Var) := Elaboration.bind n v >>= fun _ => save e

private theorem created {n : Token} (ctx : Context allowed q) (lt : v < q.store.size) :
    Tracks q (against q v) (attached n.text) (create n e v) := by
  have first := introduce n false false ctx lt
  have h := Tracks.sequence (next := fun _ => save e) (rules := fun _ => Rule.value (false,·))
    ((basis allowed).captureType ctx lt) first (fun _ _ _ st => saved (ctx.after st))
  exact h.congr (by simp [sequence,Rule.then,Rule.value,introduces,attached,against,Basis.withType,basis,and_assoc])

private def demand (n : Token) (e : Expr) (v : Var) : Solve Bool := do
  require (.bindable n.toSite v)
  create n e v

private def recorded (c : Config) (n : Token) : Rule (World × Ty) (Bool × World) :=
  fun g out ds => g.1.introduced n.text = false ∧ out = (false,install g.1 n.text g.2) ∧ ds = [bindUse c n g.2]

private theorem demanded (ctx : Context allowed q) (lt : v < q.store.size) :
    Tracks q (against q v) (recorded (config q) n) (demand n e v) := by
  have mark := requirement_defines (ctx := against q v) (site := n.toSite) (kind := .bindable)
    ctx.ready lt Prod.snd (fun _ => rfl)
  let next : Rule ((World × Ty) × Unit) (Bool × World) := fun g => attached n.text g.1
  have all := after_value (then_ := fun _ => create n e v) (more := next)
    ((basis allowed).captureType ctx lt) mark (by
      intro _ z cs made
      have k := created (n := n) (e := e) (ctx.after made.state) (Nat.lt_of_lt_of_le lt made.state.size)
      exact k.congr (by simp [against,same_world made.state.same,extended,next,Basis.withType,basis]))
  exact all.congr (by simp [Rule.then,Rule.emit,recorded,next,attached,bindUse,config,Basis.withType,basis,against,and_assoc])

private theorem binding (n ann e lead) : action (.bind n ann e) lead = read ann e >>= demand n e := by
  unfold demand create save
  simp [action,Elaboration.statement,read,bind_assoc]

theorem binds (expr : Term allowed e) (ctx : Context allowed q) (mark : OrdinaryNote q.env ann) :
    Tracks q (world q) (step (config q) (.bind n ann e)) (action (.bind n ann e) lead) := by
  rw [binding]
  have h := after_value (then_ := demand n e) (more := recorded (config q) n)
    ctx.captures (marked expr ctx mark) (by
      intro v z cs made
      have end_ := demanded (n := n) (e := e) (ctx.after made.state) made.result
      rw [stable made.state.same] at end_
      exact end_.congr (by simp [extended,variableRead,against,same_world made.state.same]))
  exact h.congr (by simp [binding_iff,Rule.then,Marked,recorded,config,and_assoc])

end ViveProofs.Inference.Bodies.Blocks
