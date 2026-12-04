-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Schedules.Results
import Vive.C.Service.Body.Scheduling.Starting.Only

/-!
# Native service invocation with independent creation results

A caller supplies arbitrary outcomes for each pthread creation.
Completed worker results agree with the source. The parsed
required-launch check accounts exactly for an early status 70.
Under recurrent lane selection and successful mandatory starts,
the stock source result eventually becomes available.
-/
namespace Vive.Compiler.Service.Worker.Schedules

open C.Service.Body.Scheduling (driver Recurrent Prompt matching)
open C.Service.Body.Scheduling.Starting (Plan Supplied Rejected Decisions)
open C.Service (Response Report)
open Runtime.Service (RunOptions)

abbrev Independent (c : Product p trusted opts) (model : Backend := backend c.unit)
    (profile : C.Service.Body.Scheduling.Profile := .fine) := Certificate c model profile .either

namespace Independent
variable {c : Product p trusted opts} {model : Backend} {profile : C.Service.Body.Scheduling.Profile}
variable (cert : Independent c model profile) {cfg : RunOptions} {pick : Decisions}

def fixed : Certificate c model profile :=
  ⟨cert.toImage,cert.launches,fun cfg => by
    obtain ⟨out,source,plan⟩ := cert.works cfg
    exact ⟨out,source,Plan.fixed plan⟩⟩

theorem ready (src : Worker.source c.graph cfg model.observe = .ok answer) :
    Plan model.defs cfg cert.body (matching cert.body answer) cert.budget profile := by
  obtain ⟨_,same,ok⟩ := cert.works cfg
  cases Except.ok.inj (same.symm.trans src)
  exact ok

theorem exit_iff (out : C.Service.Body.Scheduling.Starting.run model.defs cfg cert.body pick k profile.granularity = some s) :
    s.1 = .exit 70 ↔ ∃ i < k, Rejected model.defs cfg cert.body pick i profile.granularity := by
  obtain ⟨_,_,ok⟩ := cert.works cfg
  exact C.Service.Body.Scheduling.Failure.exit_iff.symm.trans (Plan.refused_iff ok out)

theorem completed (got : (driver model.defs pick profile.granularity).worker cfg cert.body.input n = some worker) :
    ∃ done, cert.body.finish worker = .ok done ∧ Worker.Public (run c.graph cfg) (some done.answer) model.observe := by
  obtain ⟨_,src,ok⟩ := cert.works cfg
  obtain ⟨done,issued,rfl⟩ := Plan.completed ok got
  exact ⟨done,issued,public src⟩

def execute (pick : Decisions) (environment : Bool) (cfg : RunOptions) (n : Nat) :=
  cert.body.execute true environment (implementation (driver model.defs pick profile.granularity) cfg n)

theorem emits (fair : Recurrent (Prod.fst ∘ pick)) (supply : Supplied model.defs cfg cert.body pick profile.granularity)
    (expected : Worker.source c.graph cfg model.observe = .ok (some answer))
    (env : cert.body.environment = false ∨ environment = true) :
    ∃ d, (Prompt (Prod.fst ∘ pick) → d ≤ cert.budget) ∧ ∀ n ≥ d, cert.execute pick environment cfg n = .ok answer := by
  obtain ⟨d,w,done,bound,ret,eq,all⟩ := (cert.ready expected).completes fair supply
  refine ⟨d,bound,fun n enough => ?_⟩
  have value : implementation (driver model.defs pick profile.granularity) cfg n cert.body.input = .ok w := by
    rw [implementation,all n enough]
    rfl
  exact (cert.body.ran env value).trans (by simp [ret,Except.map,eq])

theorem reported (fair : Recurrent (Prod.fst ∘ pick))
    (supply : Supplied model.defs cfg cert.body pick profile.granularity) (text_ : run c.graph cfg = .ok text)
    (env : cert.body.environment = false ∨ environment = true) :
    ∃ report d, Report.decode text = .ok report ∧ (Prompt (Prod.fst ∘ pick) → d ≤ cert.budget) ∧
      ∀ n ≥ d, cert.execute pick environment cfg n = .ok (Response.ordinary model.observe report) := by
  obtain ⟨x,src,_⟩ := cert.works cfg
  have want := public src
  cases x with
  | none => simp [Public,text_] at want
  | some out =>
    simp only [Public,text_,Wrapper.expected] at want
    cases hit : Report.decode text <;> simp only [hit,Except.map] at want <;> cases want
    obtain ⟨d,le,done⟩ := cert.emits fair supply src env
    exact ⟨_,d,rfl,le,done⟩

theorem fault (fair : Recurrent (Prod.fst ∘ pick))
    (supply : Supplied model.defs cfg cert.body pick profile.granularity) (terminal : Wrapper.completed c.graph cfg = some info)
    (why : info.text = .error msg) (env : cert.body.environment = false ∨ environment = true) :
    ∃ d, (Prompt (Prod.fst ∘ pick) → d ≤ cert.budget) ∧ ∀ n ≥ d, cert.execute pick environment cfg n = .ok .failure := by
  have src : Worker.source c.graph cfg model.observe = .ok (some .failure) := by
    simp [Worker.complete terminal,why,Wrapper.expected,Except.map]
  exact cert.emits fair supply src env

theorem invocation (fair : Recurrent (Prod.fst ∘ pick))
    (supply : Supplied model.defs cfg cert.body pick profile.granularity) (route : flags? p args = some flags)
    (parsed_ : RunOptions.parse {} flags = .ok cfg) (use_ : observe || Vive.Compiler.Service.selected p)
    (env : cert.body.environment = false ∨ environment = true) (text_ : Vive.Compiler.reference p args = .ok text) :
    Vive.Compiler.executable p observe policy trusted opts = .ok c.unit ∧ cert.text ∈ c.unit.definitions ∧
      ∃ report d, Report.decode text = .ok report ∧ (Prompt (Prod.fst ∘ pick) → d ≤ cert.budget) ∧
        ∀ n ≥ d, cert.execute pick environment cfg n = .ok (Response.ordinary model.observe report) := by
  rw [c.reference route,parsed_] at text_
  exact ⟨c.executable use_,cert.toImage.definition,cert.reported fair supply ((c.reports cfg).trans text_) env⟩

end Independent

end Vive.Compiler.Service.Worker.Schedules
