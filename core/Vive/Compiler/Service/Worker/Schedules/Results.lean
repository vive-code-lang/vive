-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Schedules.Verify
import Vive.Compiler.Service.Worker.Invocation

/-!
# Public reports and stranded scopes under arbitrary selectors

Every finite prefix follows the parsed labels. If the source returns,
each completed native schedule publishes its response, and every
recurrent selector reaches such a return. If the source exhausts its
budget, the certificate proves permanent absence of a native result
and eventual quiescence under recurrent selection.
-/
namespace Vive.Compiler.Service.Worker.Schedules

open C.Service.Body.Parser (translation)
open Core
open Runtime.Service (RunOptions)
open C.Service (Response Report Finished)
open C.Service.Body.Scheduling (Profile Recurrent Prompt Resolved Quiet matching execution)
variable {c : Product p trusted opts} {model : Backend} {profile : Profile}

namespace Certificate
variable (cert : Certificate c model profile) {cfg : RunOptions} {ticks : Nat → Nat}

theorem resolves (src : Worker.source c.graph cfg model.observe = .ok answer) :
    Resolved model.defs cfg cert.body answer cert.budget profile := by
  obtain ⟨_,same,ok⟩ := cert.works cfg
  cases Except.ok.inj (same.symm.trans src)
  exact ok

/-- Every finite native prefix partitions each live pair's storage,
    including any suspended caller or pending child capture. -/
theorem separated (room : profile.separate)
    (seen : execution model.defs cfg cert.body ticks k profile.granularity = some s) :
    C.Service.Body.Scheduling.Inventory.Separated s.2 s.1 := by
  obtain ⟨_,_,ready⟩ := cert.works cfg
  exact ready.separated room seen

/-- Every next action preserves the captured inputs, lifetimes and
    contents reachable by all of its parked parallel siblings. -/
theorem protects (room : profile.separate)
    (seen : execution model.defs cfg cert.body ticks k profile.granularity = some s) :
    C.Service.Body.Scheduling.Shield model.defs s := by
  obtain ⟨_,_,ready⟩ := cert.works cfg
  exact (ready.protection room seen).2

/-- Each unprotected publication read follows a matching signal and
    acquire. There is at most one read and one blocked waiter. -/
theorem publication (cert : Certificate c model .fine) (cfg : RunOptions) (ticks : Nat → Nat) (k : Nat) :
    ∃ es s, execution model.defs cfg cert.body ticks k .effect = some s ∧
      C.Service.Body.Scheduling.Publishing.Recorded model.defs cert.body.input cfg ticks k es s := by
  obtain ⟨_,_,ok⟩ := cert.works cfg
  exact ok.publication ticks k

/-- A finite worker return agrees with the public source response
    even for a selector that could starve a different computation. -/
theorem completed (got : (orderAt profile.granularity ticks model.defs).worker cfg cert.body.input n = some worker) :
    ∃ done, cert.body.finish worker = .ok done ∧ Worker.Public (run c.graph cfg) (some done.answer) model.observe := by
  obtain ⟨_,src,ready⟩ := cert.works cfg
  obtain ⟨done,issued,rfl⟩ := ready.completed got
  exact ⟨done,issued,public src⟩

def execute (ticks : Nat → Nat) (environment : Bool) (cfg : RunOptions) (n : Nat) :=
  cert.body.execute true environment (implementation (orderAt profile.granularity ticks model.defs) cfg n)

theorem emits (fair : Recurrent ticks) (expected : Worker.source c.graph cfg model.observe = .ok (some answer))
    (env : cert.body.environment = false ∨ environment = true) :
    ∃ d, (Prompt ticks → d ≤ cert.budget) ∧ ∀ n ≥ d, cert.execute ticks environment cfg n = .ok answer := by
  obtain ⟨d,w,done,bound,ret,eq,all⟩ := (cert.resolves expected).completes fair
  refine ⟨d,bound,fun n enough => ?_⟩
  have worker : (orderAt profile.granularity ticks model.defs).worker cfg cert.body.input n = some w := all n enough
  have value : implementation (orderAt profile.granularity ticks model.defs) cfg n cert.body.input = .ok w := by
    rw [implementation,worker]
    rfl
  exact (cert.body.ran env value).trans (by simp [ret,Except.map,eq])

theorem reported (fair : Recurrent ticks) (text_ : run c.graph cfg = .ok text)
    (env : cert.body.environment = false ∨ environment = true) :
    ∃ report d, Report.decode text = .ok report ∧ (Prompt ticks → d ≤ cert.budget) ∧
      ∀ n ≥ d, cert.execute ticks environment cfg n = .ok (Response.ordinary model.observe report) := by
  obtain ⟨x,src,_⟩ := cert.works cfg
  have want := public src
  cases x with
  | none => simp [Public,text_] at want
  | some out =>
    simp only [Public,text_,Wrapper.expected] at want
    cases hit : Report.decode text <;> simp only [hit,Except.map] at want <;> cases want
    obtain ⟨d,le,done⟩ := cert.emits fair src env
    exact ⟨_,d,rfl,le,done⟩

theorem fault (fair : Recurrent ticks) (terminal : Wrapper.completed c.graph cfg = some info)
    (why : info.text = .error msg) (env : cert.body.environment = false ∨ environment = true) :
    ∃ d, (Prompt ticks → d ≤ cert.budget) ∧ ∀ n ≥ d, cert.execute ticks environment cfg n = .ok .failure := by
  have src : Worker.source c.graph cfg model.observe = .ok (some .failure) := by
    simp [Worker.complete terminal,why,Wrapper.expected,Except.map]
  exact cert.emits fair src env

theorem pending (src : Worker.source c.graph cfg model.observe = .ok none) :
    run c.graph cfg = .error diagnostic ∧
      ∀ ticks n, (orderAt profile.granularity ticks model.defs).worker cfg cert.body.input n = none := by
  exact ⟨public src, (cert.resolves src).pending⟩

theorem stranded (src : Worker.source c.graph cfg model.observe = .ok none) (fair : Recurrent ticks) :
    ∃ d s, (Prompt ticks → d ≤ cert.budget) ∧ Quiet model.defs cfg true s ∧ s.1.stopped = false ∧
      ∀ k, d ≤ k → execution model.defs cfg cert.body ticks k profile.granularity = some s :=
  (cert.resolves src).stranded fair

theorem invocation (fair : Recurrent ticks) (route : flags? p args = some flags)
    (parsed_ : RunOptions.parse {} flags = .ok cfg) (use_ : observe || Vive.Compiler.Service.selected p)
    (env : cert.body.environment = false ∨ environment = true) (text_ : Vive.Compiler.reference p args = .ok text) :
    Vive.Compiler.executable p observe policy trusted opts = .ok c.unit ∧ cert.text ∈ c.unit.definitions ∧
      ∃ report d, Report.decode text = .ok report ∧ (Prompt ticks → d ≤ cert.budget) ∧
        ∀ n ≥ d, cert.execute ticks environment cfg n = .ok (Response.ordinary model.observe report) := by
  rw [c.reference route,parsed_] at text_
  exact ⟨c.executable use_,cert.toImage.definition,cert.reported fair ((c.reports cfg).trans text_) env⟩

end Certificate

end Vive.Compiler.Service.Worker.Schedules
