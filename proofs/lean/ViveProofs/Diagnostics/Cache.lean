-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check
import ViveProofs.Diagnostics.Bodies

/-! VC-018 and VC-019. Memoization consults the cache only after
    resolving the source body. A failure is attributed to resolution,
    fresh admission or refinement of the selected procedure. -/
namespace ViveProofs.Diagnostics.Cache
open Vive.Core Admission

def key (batch : Admission.Bodies) (b : Body) :=
  inputs batch.recordIndex.get batch.callees batch.withoutErr b.decl b.scope b.code
    (CallFrame.projected (batch.plan b) b.needs)

def restored (batch : Admission.Bodies) (cache : Memo) (b : Body) :=
  cache.restore (key batch b) batch.signatures

def obtainProc (batch : Admission.Bodies) (cache : Memo) (b : Body) : Result CheckedProc :=
  (restored batch cache b).elim (batch.admit b (batch.plan b)) pure

theorem obtain_eq (batch : Admission.Bodies) (cache : Memo) (b : Body) :
    obtainProc batch cache b = .ok proc ↔ restored batch cache b = some proc ∨
      (restored batch cache b = none ∧ batch.admit b (batch.plan b) = .ok proc) := by
  unfold obtainProc
  cases restored batch cache b <;> simp [pure,Except.pure]

/-- A cache hit retains the precise refinement result. Only a miss
    can issue an error from fresh admission at this stage. -/
theorem cached_error_iff (batch : Admission.Bodies) (cache : Memo) (d : Proc) (read_ : Result Body) :
    batch.cached cache d read_ = .error msg ↔ read_ = .error msg ∨
      ∃ b, read_ = .ok b ∧
        ((restored batch cache b = none ∧ batch.admit b (batch.plan b) = .error msg) ∨
          ∃ proc, obtainProc batch cache b = .ok proc ∧ cache.refine proc batch.withoutErr = .error msg) := by
  cases read_ with
  | error e => simp [Admission.Bodies.cached,bind,Except.bind]
  | ok b =>
    change (do
      let proc ← cache.refine (← obtainProc batch cache b) batch.withoutErr
      return (⟨⟨d,proc,batch.withoutErr.contains d.name⟩,key batch b,(restored batch cache b).isSome⟩ : Row)) =
      (.error msg : Result Row) ↔ _
    cases old : restored batch cache b
    · cases fresh : batch.admit b (batch.plan b) <;> simp [obtainProc,old,fresh,bind,Except.bind,pure,Except.pure]
      cases cache.refine _ _ <;> simp
    · rename_i q
      simp [obtainProc,old,bind,Except.bind,pure,Except.pure]
      cases cache.refine q _ <;> simp

def calls (b : BoundBodies) (env : Imports) := localCalls b.source b.locals b.calls b.methods env

def body (b : BoundBodies) (env : Imports) (d : Proc) : Result Body :=
  let batch := b.batch env
  (resolveBody b.source (calls b env) b.methods d).map (Body.elaborate batch.callees batch.withoutErr)

def inspect (b : BoundBodies) (env : Imports) (memo : Option Memo) (excluded : Std.HashSet String) (d : Proc) :=
  let batch := b.batch env
  match memo with
  | none => batch.inspect excluded (body b env d)
  | some cache => (batch.cached cache d (body b env d)).map (fun (r : Admission.Row) => r.member.checked)

/-- Resolution errors reach the body's result under every cache,
    including a cache offering a previous successful procedure. -/
theorem unmasked (b : BoundBodies) (err : resolveBody b.source (calls b env) b.methods d = .error msg) :
    inspect b env memo excluded d = .error msg := by
  cases memo <;> simp [inspect,body,err,Admission.Bodies.inspect,Admission.Bodies.cached,Except.map,bind,Except.bind]

private theorem zip (xs : List α) (f : α → β) (g : α → β → Result γ) :
    (xs.zip (xs.map f)).mapM (fun (x,y) => g x y) = xs.mapM (fun x => g x (f x)) := by
  induction xs <;> simp [*]

private theorem project (xs : List α) (f : α → Result β) (g : β → γ) :
    xs.mapM (fun d => (f d).map g) = (xs.mapM f).map (List.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,ih]
    cases f x <;> cases xs.mapM f <;> rfl

theorem resolved (b : BoundBodies) (env : Imports) : (b.batch env).resolved = b.locals.map (body b env) := by
  simp only [BoundBodies.batch,prepareBodies,resolveBodies]
  rw [List.map_map]
  rfl

private theorem members (b : BoundBodies) (env : Imports) (cache : Memo) :
    (b.locals.zip (b.batch env).resolved).mapM (fun (d,r) => (b.batch env).cached cache d r) =
      b.locals.mapM (fun d => (b.batch env).cached cache d (body b env d)) := by
  rw [resolved,zip]

theorem batch_error_iff (b : BoundBodies) (env : Imports) (memo : Option Memo) (excluded : Std.HashSet String) :
    (b.batch env).check b.locals memo excluded = .error msg ↔ ∃ i, FirstError (inspect b env memo excluded) b.locals i msg := by
  cases memo with
  | none => exact Bodies.error_iff b.source b.locals b.calls b.methods env
  | some cache =>
    rw [←list_error_iff]
    simp only [Admission.Bodies.check,members]
    let f := fun d => (b.batch env).cached cache d (body b env d)
    have bound : inspect b env (some cache) excluded = fun d => (f d).map (fun (r : Admission.Row) => r.member.checked) := rfl
    rw [bound,project]
    cases b.locals.mapM f <;> simp [f,bind,Except.bind,pure,Except.pure,Except.map]

end ViveProofs.Diagnostics.Cache
