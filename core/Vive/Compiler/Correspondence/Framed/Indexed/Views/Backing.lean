-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Views.Path
import Vive.Compiler.Correspondence.ProviderEvents
import Vive.Core.Reference.FrameOccupancy.Backing
import Vive.Core.Reference.InstructionStep

/-! Between a successful projection and its use by the next
    subscript, the child retains its descriptor and backing bytes. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Views
open Core Reference
open Frame.Order (Performs EffectOf Reached)
open Interleaving (valid)

private theorem object_mem (h : quiet (.object op)) (ran : runOp policy s mem (.object op) = .ok out) :
    out.mem = mem := by
  have spec : Result.Ensures (fun x => x.mem = mem) (runOp policy s mem (.object op)) := by
    cases op <;> try contradiction
    all_goals simp only [runOp,objectOp]
    all_goals repeat' first
      | intro _
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
      | rfl
      | split
  unfold Result.Ensures at spec
  exact spec out ran

private theorem quiet_mem {op : Op} (ok : quiet op) (ran : runOp policy s m op = .ok out) (fit : valid m v) :
    Backing.Unchanged m out.mem v := by
  by_cases obj : ∃ x, op = .object x
  · obtain ⟨_,rfl⟩ := obj
    rw [object_mem ok ran]
    exact ⟨fit,rfl⟩
  exact Backing.unchanged ran (fun t eq => obj ⟨t,eq⟩)
    (fun _ _ _ _ eq => by rw [eq] at ok; contradiction)
    (fun _ _ _ _ _ _ eq => by rw [eq] at ok; contradiction) fit

private structure StableBody (names : List String) (q : CheckedProc) : Prop where
  ordinary : q.decl.nativeLeaf = none
  steps : q.code.all quietInstruction
  calls : q.callTargets ⊆ names

private def Closed (p : Checked) (names : List String) :=
  ∀ name ∈ names, ∀ q, Machine.findProc p name = .ok q → StableBody names q

private theorem closure (safe : preservesBacking p (.call name ts args ws)) :
    ∃ names, name ∈ names ∧ Closed p names := by
  cases run : Analysis.Reachable.reachableFromRoots [name] (quietTargets p) with
  | error _ => rw [preservesBacking,run] at safe; contradiction
  | ok names =>
    obtain ⟨_,reach,closed⟩ := Analysis.Reachable.reachableFromRoots_exact run
    refine ⟨names,(reach name).mpr (.root (by simp)),?_⟩
    intro n included q found
    obtain ⟨xs,checked,edges⟩ := closed n included
    simp only [quietTargets,found,bind,Except.bind] at checked
    split at checked
    · rename_i valid
      obtain ⟨local_,code⟩ := Bool.and_eq_true_iff.mp valid
      cases Except.ok.inj checked
      exact ⟨Option.isNone_iff_eq_none.mp local_,code,edges⟩
    · contradiction

private theorem StableBody.atQuiet {pc : Nat} (safe : StableBody names q)
    (hit : q.code[pc]? = some (.step op y n)) : quiet op := by
  obtain ⟨valid,eq⟩ := Array.getElem?_eq_some_iff.mp hit
  have action := Array.all_eq_true.mp safe.steps pc valid
  rw [eq] at action
  exact action

private theorem StableBody.target {pc : Nat} (safe : StableBody names q)
    (hit : q.code[pc]? = some (.step (.call name ts args ws) y n)) : name ∈ names := by
  apply safe.calls
  rw [CheckedProc.callTargets,Array.mem_toList]
  apply Array.mem_filterMap.mpr
  exact ⟨_,Array.mem_of_getElem? hit,rfl⟩

private def Retained (names : List String) (stack : List Machine.Continuation) :=
  ∀ k ∈ stack, StableBody names k.caller.proc

private def SameBacking (names : List String) (m : Memory) (v : ByteView) : Machine.Next → Prop
  | .stop (.returned ..) mem => Backing.Unchanged m mem v
  | .stop (.fault _) _ => True
  | .next g stack mem => StableBody names g.proc ∧ Retained names stack ∧ Backing.Unchanged m mem v

private theorem quietStep (step : Provider.Step p pol oracle f stack m h n k)
    (closed : Closed p names) (safe : StableBody names f.proc) (held : Retained names stack)
    (fit : valid m v) : SameBacking names m v n := by
  cases step with
  | foreign call =>
    cases call with
    | dispatch site _ found leaf _ =>
      rw [(closed _ (safe.target site) _ found).ordinary] at leaf
      contradiction
  | ordinary ran =>
    cases InstructionStep.observed ran with
    | fault _ => trivial
    | jump _ | refused _ _ => exact ⟨safe,held,fit,rfl⟩
    | ret _ =>
      cases stack with
      | nil => exact ⟨fit,rfl⟩
      | cons k rest =>
        obtain ⟨caller,others⟩ := List.forall_mem_cons.mp held
        exact ⟨caller,others,fit,rfl⟩
    | op site raw => exact ⟨safe,held,quiet_mem (safe.atQuiet site) raw fit⟩
    | call site _ hit _ =>
      have child := closed _ (safe.target site) _ (by rw [Machine.findProc,Checked.findProc?_eq,hit])
      exact ⟨child,List.forall_mem_cons.mpr ⟨safe,held⟩,fit,rfl⟩

private theorem quietRun (ran : Provider.Execution p pol oracle f stack m h outcome mem k) (closed : Closed p names) :
    outcome = .returned ok reply → StableBody names f.proc → Retained names stack → valid m v → Backing.Unchanged m mem v := by
  induction ran with
  | stop last =>
    rintro rfl safe held fit
    exact quietStep last closed safe held fit
  | next first _ ih =>
    intro status safe held fit
    obtain ⟨body,saved,before⟩ := quietStep first closed safe held fit
    have rest := ih status body saved before.valid
    exact ⟨rest.valid,rest.same.trans before.same⟩

theorem transmission (h : transmits graph dst op = true) (ran : Performs graph decl policy s op event ok t)
    (effect : EffectOf graph policy oracle event m state mem host) (fit : valid m v) :
    readByteView t dst = readByteView s dst ∧ Backing.Unchanged m mem v := by
  obtain ⟨slot,safe⟩ := Bool.and_eq_true_iff.mp h
  have same : liveAt t dst = liveAt s dst := Frame.Lifetime.unchanged (key:=.reg dst) ran slot
  refine ⟨by rw [readByteView,readByteView,same],?_⟩
  cases ran with
  | primitive raw =>
    cases effect
    unfold preservesBacking at safe
    split at safe
    · contradiction
    · exact quiet_mem safe raw fit
  | denied | scheduled => cases effect
  | declined => cases effect; exact ⟨fit,rfl⟩
  | returned =>
    cases effect with
    | returned _ found call =>
      obtain ⟨names,included,closed⟩ := closure safe
      have body := closed _ included _ found
      rw [Provider.Invocation,body.ordinary] at call
      exact quietRun call closed rfl body (by simp [Retained]) fit

end Vive.Compiler.Correspondence.Framed.Indexed.Views
