-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Divergence
import ViveProofs.Divergence.Stuck
import Vive.Core.Reference.Scheduler

/-!
VC-002, VC-015. A total-correctness judgment over the serial Reference
machine. All branches of the execution tree terminate with an observation
allowed by the caller. Provider responses may branch without a finite
bound. Requiring an enabled transition excludes a blocked call.
-/

namespace ViveProofs.Specification
open Vive.Core Reference Reference.Machine
open Vive.Compiler.Correspondence
open Divergence

/-- The caller can distinguish success, refusal and fault, and inspect
    the resulting memory and host. Fault location text is erased. -/
abbrev Postcondition (σ : Type) := Option (Bool × Slots) → Memory → σ → Prop

/-- A well-founded execution tree. The premise for live successors
    quantifies over every possible reply at a provider call. -/
inductive Total (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (post : Postcondition σ) : Machine.Frame → List Continuation → Memory → σ → Prop where
  | live (enabled : ∃ n h, Provider.Step p policy oracle f ks m s n h)
      (done : ∀ out n h, Provider.Step p policy oracle f ks m s (.stop out n) h → post (Link.outcome out) n h)
      (more : ∀ g ls n h, Provider.Step p policy oracle f ks m s (.next g ls n) h →
        Total p policy oracle post g ls n h) : Total p policy oracle post f ks m s

def Correct (graph : Checked) (root : String) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (args : Slots) (mem : Memory) (host : σ) (post : Postcondition σ) : Prop :=
  ∃ proc, graph.findProc? root = some proc ∧ Total graph policy oracle post (frame proc args) [] mem host

def Partial (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (post : Postcondition σ)
    (f : Machine.Frame) (ks : List Continuation) (m : Memory) (s : σ) : Prop :=
  ∀ out n h, Provider.Execution p policy oracle f ks m s out n h → post (Link.outcome out) n h

theorem Total.completes (total : Total p policy oracle post f ks m s) :
    ∃ out n h, Provider.Execution p policy oracle f ks m s out n h ∧ post (Link.outcome out) n h := by
  induction total with
  | live enabled done _ ih =>
    obtain ⟨next,h,step⟩ := enabled
    cases next with
    | stop out n => exact ⟨out,n,h,.stop step,done _ _ _ step⟩
    | next _ _ _ =>
      obtain ⟨out,n,last,rest,ok⟩ := ih _ _ _ _ step
      exact ⟨out,n,last,.next step rest,ok⟩

private def Open (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (post : Postcondition σ) (v : Configuration σ) :=
  Partial p policy oracle post v.frame v.stack v.memory v.host ∧
    ¬ CanBlock p policy oracle v.frame v.stack v.memory v.host ∧
    ¬ Total p policy oracle post v.frame v.stack v.memory v.host

/-- When all finite paths either continue or meet the postcondition,
    a failure of total correctness can be followed for one more step. -/
private theorem Open.more (start : Open p policy oracle post v) :
    ∃ w, Continues p policy oracle v w ∧ Open p policy oracle post w := by
  obtain ⟨ok,progress,incomplete⟩ := start
  apply Classical.byContradiction
  intro fails
  apply incomplete
  refine .live ?_ (fun _ _ _ last => ok _ _ _ (.stop last)) ?_
  · apply Classical.byContradiction
    intro blocked
    exact progress (.stop (fun n h step => blocked ⟨n,h,step⟩))
  · intro g ls n h step
    apply Classical.byContradiction
    intro rest
    apply fails
    exact ⟨⟨g,ls,n,h⟩,step,fun _ _ _ run => ok _ _ _ (.next step run),
      fun stuck => progress (.next step stuck),rest⟩

/-- The three possible ways to violate total correctness are a bad
    terminal observation, a finite path to a blocked state, and an
    infinite path. A program may admit several of them. -/
theorem Total.characterization :
    Total p policy oracle post f ks m s ↔ Partial p policy oracle post f ks m s ∧
      ¬ CanBlock p policy oracle f ks m s ∧ ¬ Diverges p policy oracle ⟨f,ks,m,s⟩ := by
  constructor
  · intro total
    induction total with
    | live enabled done _ ih =>
      refine ⟨?_,?_,?_⟩
      · intro _ _ _ run
        cases run with
        | stop last => exact done _ _ _ last
        | next first rest => exact (ih _ _ _ _ first).1 _ _ _ rest
      · intro stuck
        cases stuck with
        | stop blocked =>
          obtain ⟨n,h,step⟩ := enabled
          exact blocked n h step
        | next first rest => exact (ih _ _ _ _ first).2.1 rest
      · intro d
        obtain ⟨_,step,rest⟩ := d.tail
        exact (ih _ _ _ _ step).2.2 rest
  · rintro ⟨ok,progress,finite⟩
    apply Classical.byContradiction
    intro fails
    have start : Open p policy oracle post ⟨f,ks,m,s⟩ := ⟨ok,progress,fails⟩
    exact finite (Diverges.coinduct start (fun _ c => c.more))

variable {v : Selection.Validation src linked graph named root}

/-- Translation validation preserves total correctness for every
    postcondition of a serial execution, with the same provider and
    initial host on both sides. The proof uses separate equivalences
    for completed behavior, reachable blocking and infinite runs. -/
theorem total_iff (cert : Whole.Certificate catalog v) :
    Correct cert.meaning root policy oracle args mem host post ↔
      Correct graph root policy oracle args mem host post := by
  obtain ⟨a,b,left,right,_⟩ := cert.forward.lookup root cert.forward.rootMem
  simp only [Correct,left,right,Option.some.injEq,exists_eq_left']
  rw [Total.characterization,Total.characterization,canBlock_iff cert left right,diverges_iff cert left right]
  have partials : Partial cert.meaning policy oracle post (frame a args) [] mem host ↔
      Partial graph policy oracle post (frame b args) [] mem host := by
    constructor
    · intro ok out n h ran
      obtain ⟨_,source,same⟩ := (cert.run left right).mpr ⟨out,ran,rfl⟩
      rw [←same]
      exact ok _ _ _ source
    · intro ok out n h ran
      obtain ⟨_,actual,same⟩ := (cert.run left right).mp ⟨out,ran,rfl⟩
      rw [←same]
      exact ok _ _ _ actual
  rw [partials]

private theorem enoughFuel (ran : exec p policy fuel f ks m = .ok result) (more : fuel ≤ count) :
    exec p policy count f ks m = .ok result := by
  induction fuel generalizing count f ks m with
  | zero => simp [exec,throw] at ran
  | succ fuel ih =>
    cases count with
    | zero => omega
    | succ count =>
      obtain ⟨step,first,rest⟩ := Result.bind_ok ran
      simp only [exec,first,bind,Except.bind]
      cases step with
      | stop _ _ => exact rest
      | next _ _ _ => exact ih rest (by omega)

/-- A total source proof with no provider replies yields a result from
    the executable Reference runner whenever it selects the serial
    machine. Every sufficient instruction budget gives the same result. -/
theorem total_callable (cert : Whole.Certificate catalog v) (selected : graph.findProc? root = some q)
    (serial : graph.procs.any Capabilities.usesSchedule = false)
    (valid : Correct cert.meaning root policy Provider.closed args mem () post) :
    ∃ need out final, post (Link.outcome out) final () ∧
      ∀ fuel, need ≤ fuel → Scheduler.callable graph q args policy fuel mem = .ok (out,final) := by
  obtain ⟨_,found,total⟩ := (total_iff cert).mp valid
  cases Option.some.inj (found.symm.trans selected)
  obtain ⟨out,final,last,run,ok⟩ := total.completes
  obtain ⟨rfl,need,ran⟩ := run.closed
  refine ⟨need,out,final,ok,fun fuel more => ?_⟩
  simp [Scheduler.callable,serial,enoughFuel ran more]

end ViveProofs.Specification
