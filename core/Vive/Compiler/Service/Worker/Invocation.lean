-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Verify

/-! Connect a complete model execution to the actual caller from the
emitted translation unit. A completed response persists at any
larger label budget. -/
namespace Vive.Compiler.Service.Worker
open Core
open C.Service (Response Report Finished)
open C.Service.Body (Driver)
open Runtime.Service (RunOptions)

def implementation (d : Driver α) (cfg : RunOptions) (n : Nat) : C.Service.Implementation := fun input =>
  (d.worker cfg input n).elim (.error "the worker has no defined terminal result at this budget") .ok

namespace Certificate
variable {c : Product p trusted opts} {model : Backend} {e : Engine α} {cfg : RunOptions} (cert : Certificate c e model)

def execute (environment : Bool) (cfg : RunOptions) (n : Nat) :=
  cert.body.execute true environment (implementation (e model.defs) cfg n)

theorem result (cfg : RunOptions) :
    ∃ reply, Public (run c.graph cfg) reply model.observe ∧ target (e model.defs) cert.body cfg fuel = .ok reply := by
  obtain ⟨x,h,k⟩ := cert.agrees cfg
  exact ⟨x,public h,k⟩

theorem entered (returned : target (e model.defs) cert.body cfg fuel = .ok (some output))
    (env : cert.body.environment = false ∨ environment = true) (enough : fuel ≤ n) :
    cert.execute environment cfg n = .ok output := by
  obtain ⟨w,ran,out⟩ := received returned
  have val : implementation (e model.defs) cfg n cert.body.input = .ok w := by
    rw [implementation,(e model.defs).worker_more ran enough]
    rfl
  exact (cert.body.ran env val).trans out

theorem reported (text_ : run c.graph cfg = .ok text)
    (env : cert.body.environment = false ∨ environment = true) :
    ∃ report, Report.decode text = .ok report ∧
      ∀ n ≥ fuel, cert.execute environment cfg n = .ok (Response.ordinary model.observe report) := by
  obtain ⟨x,want,done⟩ := cert.result cfg
  cases x with
  | none => simp [Public,text_] at want
  | some out =>
    simp only [Public,text_,Wrapper.expected] at want
    cases hit : Report.decode text <;> simp only [hit,Except.map] at want <;> cases want
    exact ⟨_,rfl,fun _ more => cert.entered done env more⟩

theorem fault (terminal : Wrapper.completed c.graph cfg = some info) (why : info.text = .error msg)
    (env : cert.body.environment = false ∨ environment = true) (enough : fuel ≤ n) :
    cert.execute environment cfg n = .ok .failure := by
  obtain ⟨x,ref,done⟩ := cert.agrees cfg
  change source _ _ model.observe = .ok _ at ref
  simp only [complete terminal,why,Wrapper.expected,Except.map,Except.ok.injEq] at ref
  rw [←ref] at done
  exact cert.entered done env enough

theorem pending (unfinished : source c.graph cfg model.observe = .ok none) :
    run c.graph cfg = .error diagnostic ∧
    ∃ state, (e model.defs).walk cfg 0 fuel ((e model.defs).start cert.body.input) = some state ∧
      (e model.defs).result cert.body.input.slots.length state = none := by
  obtain ⟨x,s,t⟩ := cert.agrees cfg
  change source _ _ model.observe = .ok _ at s
  cases Except.ok.inj (s.symm.trans unfinished)
  exact ⟨public unfinished,waiting t⟩

theorem invocation (route : flags? p args = some flags) (parsed : RunOptions.parse {} flags = .ok cfg)
    (use_ : observe || Vive.Compiler.Service.selected p) (env : cert.body.environment = false ∨ environment = true)
    (text_ : Vive.Compiler.reference p args = .ok text) :
    Vive.Compiler.executable p observe policy trusted opts = .ok c.unit ∧ cert.text ∈ c.unit.definitions ∧
      ∃ report, Report.decode text = .ok report ∧
        ∀ n ≥ fuel, cert.execute environment cfg n = .ok (Response.ordinary model.observe report) := by
  rw [c.reference route,parsed] at text_
  exact ⟨c.executable use_,cert.toImage.definition,cert.reported ((c.reports cfg).trans text_) env⟩

end Certificate
end Vive.Compiler.Service.Worker
