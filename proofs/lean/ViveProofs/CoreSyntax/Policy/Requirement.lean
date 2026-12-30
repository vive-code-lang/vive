-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Graph
import ViveProofs.CoreSyntax.Policy.Check

/-! A generic body can publish an unresolved policy for a
    parameterized target. Discharge requires a concurrent verdict
    for the written application, a separate check for native
    storage and a resource check on the selected implementation. -/
namespace ViveProofs.CoreSyntax.Policy
open Vive.Core (CallRestrictions ProcInstance Result)
open Vive.Core.Effects (Permit)
open Vive.Core.Requirements (Use Fact Context reduce)
open Header (bind_iff)

def pending (ctx : Context) (name : String) (application : ProcInstance) :=
  ctx.isConcrete name = false ∧ application.types ≠ []

def worker (ctx : Context) (w : CallRestrictions) (a : ProcInstance) :=
  w.writtenEffect ctx.program ctx.procs .concurrent a = .safe ∧ w.external a.name a.types = false

def analysis (ctx : Context) (iso : CallRestrictions) : Vive.Core.Effects.Context :=
  ⟨ctx.program,ctx.procs,iso⟩

def Discharged (ctx : Context) (a : ProcInstance) (perms : List Permit) :=
  (∃ w, ctx.workers = some w ∧ worker ctx w a) ∧
    ∃ iso, ctx.isolation.get = .ok iso ∧ Accepted (analysis ctx iso) a perms

def Reduction (ctx : Context) (name : String) (use : Use) (a : ProcInstance) (ps : List Permit) (out : List Fact) :=
  (pending ctx name a ∧ out = [⟨name,use⟩]) ∨
    (¬pending ctx name a ∧ Discharged ctx a ps ∧ out = [])

private theorem pending_iff {ctx : Context} {a : ProcInstance} :
    (!ctx.isConcrete proc && !a.types.isEmpty) ↔ pending ctx proc a := by simp [pending]

private theorem worker_iff {ctx : Context} {r : CallRestrictions} {a : ProcInstance} :
    (r.writtenEffect ctx.program ctx.procs .concurrent a == .safe && !r.external a.name a.types) ↔
      worker ctx r a := by
  simp [worker,safe_iff]

private theorem map_iff (r : Result α) : r.mapError f = .ok x ↔ r = .ok x := by cases r <;> simp [Except.mapError]

theorem reduce_iff (form : (u : Use).goal = .restricted app (.allows ps)) :
    reduce ctx proc u = .ok out ↔ Reduction ctx proc u app ps out := by
  unfold reduce Reduction
  dsimp only
  rw [form]
  by_cases p : pending ctx proc app
  · simp only [pending_iff,p,if_true,true_and,not_true_eq_false,false_and,or_false,pure,Except.pure,Except.ok.injEq]
    rw [←form]
    exact eq_comm
  simp only [pending_iff,p,if_false,false_and,not_false_eq_true,true_and,false_or,pure_bind,Discharged]
  cases w : ctx.workers with
  | none => simp
  | some r =>
    dsimp only
    simp only [Option.some.injEq,exists_eq_left']
    by_cases safe : worker ctx r app
    · rw [if_pos (worker_iff.mpr safe)]
      simp only [safe,true_and,pure_bind,bind_iff,map_iff,pure,Except.pure,Except.ok.injEq]
      constructor
      · rintro ⟨iso,read,_,check,rfl⟩; exact ⟨⟨iso,read,check_iff.mp check⟩,rfl⟩
      · rintro ⟨⟨iso,read,check⟩,rfl⟩; exact ⟨iso,read,(),check_iff.mpr check,rfl⟩
    · rw [if_neg (fun h => safe (worker_iff.mp h))]
      cases stored : r.external app.name app.types <;>
        cases r.explain ctx.program Vive.Core.CallPolicy.concurrent app <;>
        simp [safe,stored,bind,Except.bind,throw,MonadExceptOf.throw]

theorem discharge_iff (form : (u : Use).goal = .restricted app (.allows ps)) :
    reduce ctx proc u = .ok [] ↔ ¬pending ctx proc app ∧ Discharged ctx app ps := by
  simp [reduce_iff form,Reduction]

theorem concrete (form : (u : Use).goal = .restricted app (.allows ps)) (when_ : ¬pending ctx proc app)
    (ok : reduce ctx proc u = .ok out) : Discharged ctx app ps :=
  ((reduce_iff form).mp ok).resolve_left (fun h => when_ h.1) |>.2.1

theorem deferred (form : (u : Use).goal = .restricted app (.allows ps)) (wait_ : pending ctx proc app) :
    reduce ctx proc u = .ok [⟨proc,u⟩] := (reduce_iff form).mpr (.inl ⟨wait_,rfl⟩)

end ViveProofs.CoreSyntax.Policy
