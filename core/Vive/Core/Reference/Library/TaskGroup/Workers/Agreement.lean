-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Workers.Tree

/-! Completed dispatches with the same queue and policy agree
    across requested worker counts. Every task journal uses
    the unique result of each ordinary callback invocation. -/
namespace Vive.Core.Reference.Library.TaskGroup.Workers

open Claim (Request)
open Provider (Oracle Execution)
open Lane (computes worked)
variable {oracle : Oracle σ} {load : σ → Store} {s : Scope} {r : Request}

private theorem payload {x y : Value} (one : Prefix (worked ok x) slots) (two : Prefix (worked ok y) slots) : x = y := by
  have size : (worked ok x).size = (worked ok y).size := by cases ok <;> rfl
  unfold Prefix at one two
  rw [size,two] at one
  cases ok <;> simpa [worked] using one.symm

theorem computed (a : computes f policy job before ok x m) (b : computes f policy job before tag y n) :
    ok = tag ∧ x = y ∧ m = n := by
  obtain ⟨u,one⟩ := a
  obtain ⟨v,two⟩ := b
  obtain ⟨slots,e,h⟩ := one.extend (Nat.le_max_left u v)
  obtain ⟨other,f,k⟩ := two.extend (Nat.le_max_right u v)
  cases e.symm.trans f
  exact ⟨rfl,payload h k,rfl⟩

theorem finished (past : Lane.History act r c xs t d) (done_ : Lane.ended r c) : xs = [] ∧ t = r ∧ d = c := by
  cases past with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | next job _ => rcases done_ with impossible|bad; cases impossible; simp [job.claimed] at bad

theorem unique (one : Lane.History (computes f) r c xs t d) (a : Lane.ended t d)
    (two : Lane.History (computes f) r c ys u e) (b : Lane.ended u e) :
    xs = ys ∧ t = u ∧ d = e := by
  induction one generalizing ys u e with
  | nil =>
    obtain ⟨rfl,rfl,rfl⟩ := finished two a
    exact ⟨rfl,rfl,rfl⟩
  | next job tail ih =>
    cases two with
    | nil => rcases b with bad|bad; cases bad; simp [job.claimed] at bad
    | next other trace =>
      obtain ⟨rfl,rfl,rfl⟩ := computed job.work other.work
      obtain ⟨rfl,rfl,rfl⟩ := ih a trace b
      exact ⟨rfl,rfl,rfl⟩

theorem Completed.agree {read : τ → Store} (a : Completed s load (computes f) r c m k)
    (b : Completed s read (computes f) r c n u) : m = n ∧ load k = read u := by
  obtain ⟨_,_,_,one,end_,ready,rfl⟩ := a
  obtain ⟨_,_,_,two,more,state,rfl⟩ := b
  obtain ⟨rfl,rfl,rfl⟩ := unique one end_ two more
  exact ⟨rfl,ready.trans state.symm⟩

theorem Linked.agree (l : Linked source p q) (self_ : p.findProc? q.decl.name = some q)
    (ports : Ports p oracle load s.id.queue s.element) (ty : l.element = s.element) (valid : l.valid r)
    (ready : s.ready load r.original c h)
    (first : Execution p r.policy oracle (Machine.frame q (actual s r.pool one)) [] r.memory h stop m k)
    (second : Execution p r.policy oracle (Machine.frame q (actual s r.pool two)) [] r.memory h tag n u) :
    m = n ∧ load k = load u :=
  (l.history self_ ports ty valid ready first).2.agree (l.history self_ ports ty valid ready second).2

end Vive.Core.Reference.Library.TaskGroup.Workers
