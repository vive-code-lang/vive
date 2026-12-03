-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Observations
import Vive.Core.Reference.Provider.Invocation
import Vive.Core.Reference.Provider.Prefix

/-! Consecutive actions share their memory and host state. Each
    completed call accounts for an actual invocation of its worker
    on the exact prepared operands and the caller's current state. -/
namespace Vive.Compiler.Correspondence.Frame.Order
open Core Reference

inductive EffectOf (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) :
    Event → Memory → σ → Memory → σ → Prop where
  | primitive : EffectOf p policy oracle (.primitive m out) m h out.mem h
  | declined (refused : call.prepared = .ok none) : EffectOf p policy oracle (.declined call) m h m h
  | returned (prepared : call.prepared = .ok (some (args,parents))) (found : Machine.findProc p call.name = .ok proc)
      (run : Provider.Invocation p policy oracle proc args m h (.returned ok reply) mem host) :
      EffectOf p policy oracle (.returned call ok (restoreParents parents reply)) m h mem host

abbrev Transition (σ : Type) := Event → Memory → σ → Memory → σ → Prop

inductive Series (step : Transition σ) :
    List Event → Memory → σ → Memory → σ → Prop where
  | nil : Series step [] m h m h
  | cons (first : step e m h mid k) (rest : Series step xs mid k mem host) :
      Series step (e::xs) m h mem host

abbrev Effects (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) := Series (EffectOf p policy oracle)

variable {step : Transition σ} {p : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ} {m mem mid : Memory} {s t : Slots}

theorem Series.append (left : Series step xs m h mid k) (right : Series step ys mid k mem host) :
    Series step (xs++ys) m h mem host := by
  induction left with
  | nil => exact right
  | cons x _ ih => exact .cons x (ih right)

theorem Series.split (all : Series step (xs++ys) m h mem host) :
    ∃ mid k, Series step xs m h mid k ∧ Series step ys mid k mem host := by
  induction xs generalizing m h with
  | nil => exact ⟨_,_,.nil,all⟩
  | cons a xs ih =>
    cases all with
    | cons first rest =>
      obtain ⟨_,_,left,right⟩ := ih rest
      exact ⟨_,_,.cons first left,right⟩

theorem Series.last (all : Series step (xs++[e]) m h mem host) :
    ∃ mid k, Series step xs m h mid k ∧ step e mid k mem host := by
  obtain ⟨_,_,left,right⟩ := all.split
  cases right with | cons e rest => cases rest; exact ⟨_,_,left,e⟩

theorem Series.map {other : Transition σ} (path : Series step xs m h mem host)
    (f : ∀ e a h b k, step e a h b k → other e a h b k) : Series other xs m h mem host := by
  induction path with
  | nil => exact .nil
  | cons h _ ih => exact .cons (f _ _ _ _ _ h) ih

theorem Effects.primitive (path : Effects p policy oracle (xs ++ Event.primitive mid out :: ys) m h mem host) :
    ∃ k, Effects p policy oracle xs m h mid k ∧ Effects p policy oracle ys out.mem k mem host := by
  obtain ⟨_,_,left,right⟩ := path.split
  cases right with | cons e rest => cases e; exact ⟨_,left,rest⟩

theorem Effects.invocation (path : Effects p policy oracle (xs ++ Event.returned request ok slots :: ys) m h mem host) :
    ∃ before entry proc values parents reply after exit_,
      Effects p policy oracle xs m h before entry ∧
      request.prepared = .ok (some (values,parents)) ∧ Machine.findProc p request.name = .ok proc ∧
      Provider.Invocation p policy oracle proc values before entry (.returned ok reply) after exit_ ∧
      slots = restoreParents parents reply ∧ Effects p policy oracle ys after exit_ mem host := by
  obtain ⟨_,_,left,right⟩ := path.split
  cases right with
  | cons e rest =>
    cases e with | returned prepare found sent => exact ⟨_,_,_,_,_,_,_,_,left,prepare,found,sent,rfl,rest⟩

theorem Reply.invoked {host : σ} {worker : CheckedProc} {request : Invocation} (prep : request.prepared = .ok (some (args,parents)))
    (found : Machine.findProc p request.name = .ok worker)
    (run : Provider.Invocation p policy oracle worker args m h (.returned ok slots) mem host) :
    Reply p policy request ok (restoreParents parents slots) := by
  have target : p.findProc? request.name = some worker := by
    simpa only [Checked.findProc?_eq] using Provider.resolved found
  cases native : worker.decl.nativeLeaf with
  | some leaf => exact .host prep target native
  | none =>
    simp only [Provider.Invocation,native] at run
    obtain ⟨_,path,exit_⟩ := run.history (supplied:=fun _ _ _ _ => True) (by unfold Provider.Supplies; intros; trivial)
    exact .process prep target path exit_

private theorem proceed {f : Machine.Frame} (hit : f.proc.code[f.pc]? = some (.step op y n))
    (ran : runOp policy f.slots m op = .ok out) :
    Machine.advance p policy f ks m = .ok (.next {f with pc := if out.ok then y else n,slots := out.slots} ks out.mem) := by
  simp only [Machine.advance,hit]
  split <;> try contradiction
  all_goals simp_all [bind,Except.bind,pure,Except.pure]
  simp [runOp,throw] at ran

variable {root : CheckedProc} {args₀ : Slots} {initial : Memory} {state : σ}
open Provider (Prefix)

theorem enter {f : Machine.Frame} (before : Prefix p policy oracle root args₀ initial state f ks m h)
    (site : f.proc.code[f.pc]? = some (.step (.call n ts args ws) y z))
    (prep : prepareCall f.slots args ws = .ok (some (values,parents))) (target : Machine.findProc p n = .ok proc)
    (body : proc.decl.nativeLeaf = none) :
    Prefix p policy oracle root args₀ initial state (Machine.frame proc values) (Provider.save f args parents y z :: ks) m h :=
  .next before (.ordinary (by simp [Machine.advance,site,prep,target,body,Provider.save,bind,Except.bind,pure,Except.pure]))

private theorem resume (run : Provider.Execution p policy oracle f ks m h result mem host)
    (returned : result = .returned ok slots)
    (before : Prefix p policy oracle root args₀ initial state f (ks++caller::tail_) m h) :
    Prefix p policy oracle root args₀ initial state (ParallelReturn.resumeCaller caller ok slots) tail_ mem host := by
  induction run with
  | stop last => cases returned; exact .next before (last.under caller tail_)
  | next one _ ih => exact ih returned (.next before (one.under caller tail_))

private theorem sent {f : Machine.Frame}
    (site : f.proc.code[f.pc]? = some (.step (.call n ts args ws) y z))
    (prep : prepareCall f.slots args ws = .ok (some (values,parents))) (target : Machine.findProc p n = .ok proc)
    (run : Provider.Invocation p policy oracle proc values m h (.returned ok slots) mem host)
    (before : Prefix p policy oracle root args₀ initial state f ks m h) :
    Prefix p policy oracle root args₀ initial state (ParallelReturn.resumeCaller (Provider.save f args parents y z) ok slots) ks mem host := by
  cases native : proc.decl.nativeLeaf with
  | none =>
    simp only [Provider.Invocation,native] at run
    exact resume run rfl (enter before site prep target native)
  | some leaf =>
    simp only [Provider.Invocation,native] at run
    obtain ⟨out,ran,eq,rfl⟩ := run
    cases eq
    exact .next before (.foreign (.dispatch site prep target native ran))

private theorem Performs.extend {q : CheckedProc} (site : q.code[pc]? = some (.step op y n))
    (act : Performs p q.decl policy s op event ok t) (e : EffectOf p policy oracle event m h mid k)
    (before : Prefix p policy oracle root args₀ initial state ⟨q,pc,s⟩ ks m h) :
    Prefix p policy oracle root args₀ initial state ⟨q,if ok then y else n,t⟩ ks mid k := by
  cases act with
  | primitive raw => cases e; exact .next before (.ordinary (proceed site raw))
  | scheduled | denied => cases e
  | declined refuse =>
    cases e
    exact .next before (.ordinary (by simp [Machine.advance,site,refuse,bind,Except.bind,pure,Except.pure]))
  | returned =>
    cases e with
    | returned prep found ran => exact sent (f:=⟨q,pc,s⟩) site prep found ran before

/-- The paired instruction and effect histories reconstruct an
    actual stepwise run with the caller’s remaining stack. -/
theorem Actual.extend (ran : Actual p q policy start pc slots events) (effects : Effects p policy oracle events m h mid k)
    (before : Prefix p policy oracle root args₀ initial state ⟨q,0,start⟩ ks m h) :
    Prefix p policy oracle root args₀ initial state ⟨q,pc,slots⟩ ks mid k := by
  induction ran generalizing mid k with
  | start => cases effects; exact before
  | jump _ site ih => exact .next (ih effects) (.ordinary (by simp [Machine.advance,site,pure,Except.pure]))
  | act _ site act ih =>
    obtain ⟨_,_,left,right⟩ := effects.last
    exact act.extend site right (ih left)
  | localTransfer no => contradiction

private theorem finish (began : Prefix p policy oracle root args₀ initial state f ks mid k)
    (rest : Provider.Execution p policy oracle f ks mid k result mem host) :
    Provider.Execution p policy oracle (Machine.frame root args₀) [] initial state result mem host := by
  induction began with
  | begin => exact rest
  | next _ step ih => exact ih (.next step rest)

theorem Actual.result (ran : Actual p q policy (entrySlots q args) pc slots events)
    (effects : Effects p policy oracle events m h mem host) (ret : q.code[pc]? = some (.ret ok)) :
    Provider.Execution p policy oracle (Machine.frame q args) [] m h (.returned ok slots) mem host :=
  finish (ran.extend effects .begin) (.stop (.ordinary (by simp [Machine.advance,ret,pure,Except.pure])))

end Vive.Compiler.Correspondence.Frame.Order
