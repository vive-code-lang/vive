-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Bindings

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open Effects.Generation (Relates)
open scoped ViveProofs.Scheduling.Scope.Usage

private def cycle (test : Solve Unit) (body : Solve Bool) : Solve Bool := do
  let start ← get
  modify beginLoop
  test
  discard body
  modify (endLoop start)
  return false

private theorem cycle_rule (test : Checks p a false) (body : Checks q b false) : Controls (Loop p q) (cycle a b) := by
  intro s t flag h
  simp [cycle,and_assoc,-Bool.exists_bool] at h
  obtain ⟨_,_,first,_,⟨_,second⟩,rfl,rfl⟩ := h
  exact loop (test.success first) (body.success second)

private def condition (e : Expr) : Solve Unit := do
  discard <| Elaboration.expression e (some (← fresh (some boolTy)))

private theorem condition_uses (e : Expr) : Checks (ofExpr e) (condition e) false :=
  Checks.before (fresh_still _) (fun _ => Relates.discard (expr ..))

theorem while_ (ok : Controls (ofBlock b) (Elaboration.statements b)) :
    Controls (command (.loop c b)) (check (.loop c b) top) := by
  have rule := cycle_rule (condition_uses c) ok.checks.nested
  simp only [cycle,condition,bind_assoc] at rule
  exact rule

private theorem counted (ok : Controls (ofBlock b) (Elaboration.statements b)) (t : Token) (x : Var) :
    Controls (Loop idle (ofBlock b)) (do
      let pending := (← get).pending
      modify fun q => {q with inside := q.inside+1}
      discard <| nested do Elaboration.bind t x true; Elaboration.statements b
      modify fun q => {q with inside := q.inside-1,pending}
      return false) := by
  have inner : Checks (ofBlock b) (Elaboration.bind t x true >>= fun _ => Elaboration.statements b) false :=
    Checks.before (bind_still ..) (fun _ => ok.checks)
  have rule := cycle_rule (Still.pure ()) inner.nested
  simp only [cycle,pure_bind] at rule
  exact rule

theorem count_ (ok : Controls (ofBlock b) (Elaboration.statements b)) :
    Controls (command (.count t e b)) (check (.count t e b) top) := by
  simp only [command,ofStmt,check,Elaboration.statement,pure_bind,bind_pure]
  repeat' first
    | with_reducible apply counted ok
    | with_reducible apply Controls.then_ (expr ..)
    | (with_reducible apply Controls.before; case l => preserve)
    | (with_reducible intro)
    | simp only
    | split

end ViveProofs.Scheduling.Scope.Usage
