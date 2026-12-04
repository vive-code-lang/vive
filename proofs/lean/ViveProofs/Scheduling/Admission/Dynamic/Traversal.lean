-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Transition
import ViveProofs.Concurrency.Serial.Family

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Machine (Frame Continuation Next Stop)

abbrev Rule (σ : Type) := Frame → List Continuation → Memory → σ → Next → σ → Prop

/-- An invocation and its complete sequence of ordinary or
    supplier steps, counting the return as the last step. -/
inductive Traversal (step : Rule σ) : Frame → List Continuation → Memory × σ → Nat → Stop → Memory × σ → Prop where
  | stop {x z : Memory × σ} (last : step f ks x.1 x.2 (.stop tag z.1) z.2) : Traversal step f ks x 1 tag z
  | more {x y : Memory × σ} (first : step f ks x.1 x.2 (.next g stack y.1) y.2)
      (tail : Traversal step g stack y n tag z) : Traversal step f ks x (n+1) tag z

open ViveProofs.Concurrency.Serial (Known)

structure Extends (step : Rule σ) (p : Checked) (pol : RunPolicy) (env : Provider.Oracle σ) : Prop where
  kept : ∀ {f ks m b g stack u next}, Known p f ks → step f ks m b (.next g stack u) next → Known p g stack
  sends : ∀ {f ks m b out next}, f.proc ∈ p.procs → step f ks m b out next →
    Provider.Step (Virtual.graph p) pol env ((Virtual.map p).frame f) ((Virtual.map p).stack ks) m b ((Virtual.map p).next out) next

def Reflects (step : Rule σ) (p : Checked) (pol : RunPolicy) (env : Provider.Oracle σ) :=
  ∀ {f ks m b out next}, f.proc ∈ p.procs → Provider.Step (Virtual.graph p) pol env
    ((Virtual.map p).frame f) ((Virtual.map p).stack ks) m b out next →
    ∃ v, step f ks m b v next ∧ (Virtual.map p).next v = out

variable {step : Rule σ} {env : Provider.Oracle σ} {f : Frame}

theorem Traversal.transfer (r : Traversal step f ks x n tag z) (ok : Extends step p pol env) (known : Known p f ks) :
    Provider.Execution (Virtual.graph p) pol env ((Virtual.map p).frame f) ((Virtual.map p).stack ks)
      x.1 x.2 tag z.1 z.2 := by
  induction r with
  | stop last => exact .stop (ok.sends known.1 last)
  | more first _ ih => exact .next (ok.sends known.1 first) (ih (ok.kept known first))

private theorem actual (ok : Extends step p pol env) (back : Reflects step p pol env)
    (r : Provider.Execution (Virtual.graph p) pol env copy_ callers m b tag u k)
    (here : copy_ = (Virtual.map p).frame f) (saved : callers = (Virtual.map p).stack ks) (known : Known p f ks) :
    ∃ n, Traversal step f ks (m,b) n tag (u,k) := by
  induction r generalizing f ks with
  | stop last =>
    rw [here,saved] at last
    obtain ⟨g,move,edge⟩ := back known.1 last
    cases g <;> cases edge
    exact ⟨1,.stop move⟩
  | next first rest ih =>
    rw [here,saved] at first
    obtain ⟨g,move,edge⟩ := back known.1 first
    cases g <;> cases edge
    obtain ⟨n,more⟩ := ih rfl rfl (ok.kept known move)
    exact ⟨n+1,.more move more⟩

theorem traversal_iff (ok : Extends step p pol env) (back : Reflects step p pol env) (known : Known p f ks) :
    (∃ n, Traversal step f ks x n tag z) ↔
      Provider.Execution (Virtual.graph p) pol env ((Virtual.map p).frame f) ((Virtual.map p).stack ks)
        x.1 x.2 tag z.1 z.2 :=
  ⟨fun ⟨_,run⟩ => run.transfer ok known,fun h => actual ok back h rfl rfl known⟩

open Vive.Compiler.Correspondence.Lexical (resultWidth emitted)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned returned executes)

abbrev entry (q : CheckedProc) (xs : Actuals) :=
  Vive.Compiler.Correspondence.Lexical.Borrowed.start q xs (resultWidth q)

theorem executes_iff (ok : Extends step p pol env) (back : Reflects step p pol env) (found : p.findProc? key = some q) :
    executes (Virtual.graph p) (Virtual.worker p q) pol env xs x v z ↔
      aligned q xs ∧ ∃ slots n, Traversal step (entry q xs) [] x n (.returned v.isSome slots) z ∧
        emitted xs.length (resultWidth q) v slots ∧ returned xs slots := by
  have known : Known p (entry q xs) [] := Known.entry (name := key) (by rw [Machine.findProc,found])
  constructor
  · rintro ⟨fit,slots,run,vals,views⟩
    obtain ⟨n,path⟩ := (traversal_iff ok back known).mpr run
    exact ⟨fit,slots,n,path,vals,views⟩
  · rintro ⟨fit,slots,n,path,vals,views⟩
    exact ⟨fit,slots,path.transfer ok known,vals,views⟩

end ViveProofs.Scheduling.Admission.Dynamic
