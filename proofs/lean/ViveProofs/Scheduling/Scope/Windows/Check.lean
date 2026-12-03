-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Windows.Coverage
import ViveProofs.Scheduling.Scope.Windows.Extent

namespace ViveProofs.Scheduling.Scope.Windows
open Vive.Surface Vive.Surface.Concurrency

def TypedAt (fn : CheckedFunction) (e : Expr) (ty : Ty) :=
  ∃ info, fn.exprs[e.site.key]? = some info ∧ info.type = ty

private theorem typed (h : typeAt fn e = .ok ty) : TypedAt fn e ty := by
  unfold typeAt at h
  split at h <;> cases h
  exact ⟨_,by assumption,rfl⟩

def Operand (types : TypeEnv) (fn : CheckedFunction) (arg : Expr) :=
  ∃ ty, TypedAt fn arg ty ∧ if arg matches .window .. then ty = .view .mutableBytes else copyable types ty

def WorkerCall (types : TypeEnv) (fn : CheckedFunction) (call : Expr) :=
  ∃ name args ty, call = .call name args ∧ TypedAt fn call ty ∧ copyable types ty ∧
    ∀ arg ∈ args, Operand types fn arg

/-- Mutable dispatch checks the payload of the worker's result and
    all of its operands. The window has editable byte type and the
    surrounding operands are copyable values. -/
theorem checkedWorker (ok : partitionCaptures types fn call = .ok ()) : WorkerCall types fn call := by
  unfold partitionCaptures at ok
  split at ok <;> try contradiction
  rename_i name args
  obtain ⟨ty,read,ok⟩ := Vive.Core.Result.bind_ok ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i payload
  refine ⟨name,args,ty,rfl,typed read,payload,?_⟩
  simp only [pure_bind] at ok
  obtain ⟨_,loop,_⟩ := Vive.Core.Result.bind_ok ok
  refine every (P := Operand types fn) loop ?_
  intro arg _ _ accepted
  unfold Operand
  split at accepted
  all_goals obtain ⟨ty,known,rest⟩ := Vive.Core.Result.bind_ok accepted
  all_goals split at rest <;> cases rest
  all_goals refine ⟨⟨_,rfl⟩,ty,typed known,?_⟩
  all_goals simp_all

/-- Canonical lexical evidence for a selected window partition. -/
structure Checked (types : TypeEnv) (fn : CheckedFunction) (setup : Array Stmt)
    (plan : Concurrency.Scope) (p : Partition) : Prop where
  layout : Partitioned plan.workers.toList p
  edges : Covered types fn setup p
  end_ : Sized types fn setup p
  params : Formals types (paired fn) 1
  workers : ∀ w ∈ plan.workers, WorkerCall types fn w.call

def Target (fn : CheckedFunction) (e : Expr) (name : String) :=
  (fn.exprs[e.site.key]?).bind (·.call) = some (.procedure name)

theorem target_iff : sourceTarget fn e = .ok name ↔ Target fn e name := by
  unfold sourceTarget Target
  split
  · rename_i n hit
    simp [hit,pure,Except.pure]
  · rename_i absent
    constructor
    · intro bad; cases bad
    · exact fun h => (absent _ h).elim

structure CheckedScope (types : TypeEnv) (fn : CheckedFunction) (setup : Array Stmt)
    (group : Token) (body : Array Stmt) (mutable : Bool) (plan : Concurrency.Scope) : Prop where
  parsed : Parsed group body plan
  mode : (partition? plan).isSome = mutable
  targets : ∀ w ∈ plan.workers, ∃ name, Target fn w.call name
  windows : ∀ p, partition? plan = some p → Checked types fn setup plan p

/-- A successful scope check resolves every child and foreground
    call. Its mutable mode certifies the partition of the single
    incoming editable root and its original extent binding. -/
theorem checkedScope (run : checkScope types fn setup before group body = .ok mode) :
    ∃ plan, CheckedScope types fn (setup.extract 0 before) group body mode plan := by
  unfold checkScope at run
  obtain ⟨plan,parsed,run⟩ := Vive.Core.Result.bind_ok run
  obtain ⟨_,workers,run⟩ := Vive.Core.Result.bind_ok run
  have targets : ∀ w ∈ plan.workers, ∃ name, Target fn w.call name := by
    change each plan.workers (fun w => discard (sourceTarget fn w.call)) = .ok () at workers
    intro w hit
    obtain ⟨name,read,_⟩ := Vive.Core.Result.bind_ok (each_iff.mp workers w hit)
    exact ⟨name,target_iff.mp read⟩
  cases found : partition? plan <;> simp only [found,pure_bind] at run
  · obtain ⟨_,_,run⟩ := Vive.Core.Result.bind_ok run
    obtain ⟨_,_,run⟩ := Vive.Core.Result.bind_ok run
    cases run
    exact ⟨plan,scope_iff.mp parsed,by simp [found],targets,by simp [found]⟩
  · obtain ⟨_,bounds,run⟩ := Vive.Core.Result.bind_ok run
    obtain ⟨_,calls,run⟩ := Vive.Core.Result.bind_ok run
    obtain ⟨_,_,run⟩ := Vive.Core.Result.bind_ok run
    cases run
    refine ⟨plan,scope_iff.mp parsed,by simp [found],targets,?_⟩
    intro p yes
    cases Option.some.inj (found.symm.trans yes)
    have cert := covered bounds
    exact ⟨(parsed_partition parsed).mp found,cert,sized cert.extent,parent_checked cert.parent,
      fun w h => checkedWorker (each_iff.mp calls w h)⟩

theorem Checked.positions (h : Checked types fn setup plan p) :
    ∃ windows, Captured plan.workers.toList windows ∧
      (∀ w ∈ windows, origin fn w.1 = origin fn p.root) ∧
      ∀ read, Resolves fn read → Ordered read windows → ∀ i,
        windows.countP (hits read i) = if i < read p.extent then 1 else 0 :=
  partitions h.layout h.edges

end ViveProofs.Scheduling.Scope.Windows
