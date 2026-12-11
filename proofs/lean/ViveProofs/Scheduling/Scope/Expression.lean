-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Observation
import ViveProofs.Effects.Generation.Relations

namespace ViveProofs.Scheduling.Scope
open Vive.Surface

open Vive.Surface.Elaboration ViveProofs.Parser
open Effects.Generation (Relates)

/-- The solver may update unification data when it checks an expected
    type. The lexical observations and their identities are projected
    independently of the unification store. -/
structure Context where
  locals : Std.HashMap String Local
  pending : Std.HashSet String
  inside : Nat
  taskDepth : Nat
  origins : SiteMap Token
  result : Ty

def context (s : Problem) : Context := ⟨s.locals,s.pending,s.inside,s.taskDepth,s.origins,s.result⟩

private abbrev SameContext (s t : Problem) := context s = context t

private instance : Std.Refl SameContext := ⟨fun _ => rfl⟩

private theorem typed (v : Var) : Relates SameContext (typeOf v) := by
  apply Relates.modifyGet
  intro _
  rfl

private theorem unifies (site : Site) (v w : Var) : Relates SameContext (unify site v w) := by
  constructor
  intro q _ _ ran
  unfold Reads unify equate at ran
  split at ran <;> cases ran
  rfl

private theorem fails : Relates SameContext (atSite (α := α) site code msg) := ⟨fun h => (atSite_failed h).elim⟩

/-- Successful type expectations surround the core expression with
    checks that preserve the observation context and the result. -/
structure Surrounds (core actual : Solve α) : Prop where
  run : Reads actual s x t → ∃ a b, context s = context a ∧ Reads core a x b ∧ context b = context t

private theorem Surrounds.direct : Surrounds core core := ⟨fun ok => ⟨_,_,rfl,ok,rfl⟩⟩

private theorem Surrounds.after {p : Solve α} {f : α → Solve α} (more : ∀ a, Surrounds (pure a) (f a)) :
    Surrounds p (p >>= f) := by
  constructor
  intro s x t ok
  obtain ⟨v,u,read,rest⟩ := (reads_bind ..).mp ok
  obtain ⟨a,b,start,done,end_⟩ := (more v).run rest
  obtain ⟨rfl,rfl⟩ := (reads_pure ..).mp done
  exact ⟨s,u,rfl,read,start.trans end_⟩

private theorem Surrounds.before {p : Solve α} {f : α → Solve β} (check : Relates SameContext p)
    (more : ∀ a, Surrounds core (f a)) : Surrounds core (p >>= f) := by
  constructor
  intro s x t ok
  obtain ⟨v,u,read,rest⟩ := (reads_bind ..).mp ok
  obtain ⟨a,b,start,done,end_⟩ := (more v).run rest
  exact ⟨a,b,(check.success read).trans start,done,end_⟩

theorem expected (e : Expr) (expected : Option Var) : Surrounds (expressionCore e expected) (Elaboration.expression e expected) := by
  unfold Elaboration.expression
  cases expected <;> repeat' first
    | intro _
    | with_reducible exact Surrounds.direct
    | with_reducible apply Surrounds.after
    | with_reducible apply Surrounds.before
    | exact typed _
    | exact unifies _ _ _
    | exact fails
    | exact Relates.get
    | exact Relates.pure _
    | simp only [pure_bind]
    | split

private theorem Awaited.transport (h : Awaited n a v b) (input : context s = context a)
    (output : context b = context t) : Awaited n s v t := by
  simp only [context,Context.mk.injEq] at input output
  obtain ⟨locals,live,inside,depth,_⟩ := input
  obtain ⟨_,after,_,_,ids,_⟩ := output
  exact ⟨by rw [inside,depth]; exact h.withinLoop,by rw [live]; exact h.live,
    by rw [live,←after]; exact h.used,by rw [locals,←ids]; exact h.bound⟩

/-- The full expression solver, including the caller's expected type,
    applies the single-use rule to the named observation. -/
theorem await_expression (ok : Reads (Elaboration.expression (.awaitTask op arg) ctx) s v t) :
    ∃ n, arg = .name n ∧ Awaited n s v t := by
  obtain ⟨_,_,input,core,output⟩ := (expected _ ctx).run ok
  obtain ⟨n,name,consumed⟩ := await_core core
  exact ⟨n,name,consumed.transport input output⟩

theorem await_once (ok : Reads (Elaboration.expression (.awaitTask op (.name n)) ctx) s v t)
    (same : n.text = again.text) :
    ¬ Reads (Elaboration.expression (.awaitTask other (.name again)) desired) t w u := by
  intro twice
  obtain ⟨_,eq,first⟩ := await_expression ok
  obtain ⟨_,eq',second⟩ := await_expression twice
  cases Expr.name.inj eq
  cases Expr.name.inj eq'
  have still := second.live
  rw [first.used,Std.HashSet.mem_erase,same] at still
  simp at still

end ViveProofs.Scheduling.Scope
