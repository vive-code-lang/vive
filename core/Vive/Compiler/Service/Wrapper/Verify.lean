-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Wrapper.Shape
import Vive.Compiler.Service.Wrapper.Worker
import Vive.Core.Reference.FrameOccupancy.Arena.Certificate

/-!
# The parsed C caller and the structured service report

For each completed configuration, supply the worker's public
slot/bank frame, release records and library state. The parsed C
caller copies slots, collects receipts, selects the live-word mask
and invokes the granted reporters. Its result is compared with the
decoded service text for that configuration.
-/
namespace Vive.Compiler.Service.Wrapper
open Core
open Runtime.Service (RunOptions)
open C.Service (Response Report Finished)
variable {worker : C.Service.Implementation} {p : Checked} {c : Product p ts opts} {cfg : RunOptions}

/-- The unobserved wrapper publishes the Boolean exit as its process
code. The observed wrapper publishes the entire structured report.
A terminal fault uses the native failure exit in both modes. -/
def expected (observe : Bool) : Result String → Result Response
  | .ok text => (Report.decode text).map (Response.ordinary observe)
  | .error _ => .ok .failure

def Works (parsed : C.Service.Wrapper) (mode : Bool) (t : Completion) :=
  ∃ x, expected mode t.text = .ok x ∧ (parsed.finish t.worker).map Finished.answer = .ok x

private def check (body : C.Service.Wrapper) (mode : Bool) (t : Completion) : Result (PLift (Works body mode t)) := do
  match desired : expected mode t.text with
  | .error why => throw s!"reference service response: {why}"
  | .ok x =>
    match ran : (body.finish t.worker).map Finished.answer with
    | .error why => throw s!"service wrapper: {why}"
    | .ok y =>
      if equal : x = y then return ⟨⟨x,desired,ran.trans (congrArg Except.ok equal.symm)⟩⟩
      throw s!"service wrapper result {reprStr y} differs from {reprStr x}"

structure Verified (c : Product p ts opts) (mode : Bool) extends Image c.unit c.workers mode where
  correct : ∀ cfg t, completed c.workers.lowering.graph cfg = some t → Works body mode t

private def works (w : C.Service.Wrapper) (mode : Bool) : Option Completion → Prop
  | none => True
  | some t => Works w mode t

private def each (w : C.Service.Wrapper) (mode : Bool) : (t : Option Completion) → Result (PLift (works w mode t))
  | none => .ok ⟨True.intro⟩
  | some t => check w mode t

def mode (c : Product p ts opts) (observe : Bool) (results : Launch.Profiles {} (completed c.workers.lowering.graph) []) :
    Result (Verified c observe) := do
  let image ← read c.unit c.workers observe
  let all ← Reference.Ownership.Arena.each (P := fun x => works image.body observe x.2) (fun x => each image.body observe x.2) results.values
  return ⟨image,fun cfg t h => by
    obtain ⟨x,mem,eq⟩ := results.complete cfg
    have ok := all.down x mem
    rw [←eq,h] at ok
    exact ok⟩

abbrev Both (c : Product p ts opts) := Verified c false × Verified c true

def certify (c : Product p ts opts) : Result (Both c) := do
  let answers := cases c.workers.lowering.graph
  return (← mode c false answers,← mode c true answers)

theorem Verified.caller (d : Verified c observe) (term : completed c.workers.lowering.graph cfg = some t)
    (env : d.body.environment = false ∨ environment = true)
    (body : worker d.body.input = .ok t.worker) :
    ∃ output, expected observe (run c.graph cfg) = .ok output ∧ d.body.execute true environment worker = .ok output := by
  obtain ⟨answer,want,good⟩ := d.correct cfg t term
  exact ⟨answer,by rw [c.reports cfg,reported term]; exact want,(d.body.ran env body).trans good⟩

/-- A successful public report identifies a completed worker, its
canonical public frame and the exact decoded observation. -/
theorem Verified.reported (d : Verified c observe) (ran : run c.graph cfg = .ok text) :
    ∃ t report, completed c.workers.lowering.graph cfg = some t ∧ Report.decode text = .ok report ∧
      ∀ environment worker, (d.body.environment = false ∨ environment = true) → worker d.body.input = .ok t.worker →
        d.body.execute true environment worker = .ok (Response.ordinary observe report) := by
  obtain ⟨t,term⟩ := captures ((c.reports cfg).symm.trans ran)
  have text_ := (Wrapper.reported term).symm.trans ((c.reports cfg).symm.trans ran)
  obtain ⟨answer,ok,replied⟩ := d.correct cfg t term
  rw [text_,expected] at ok
  cases read : Report.decode text <;> simp only [read,Except.map] at ok <;> cases ok
  exact ⟨t,_,term,rfl,fun _ _ env body => (d.body.ran env body).trans replied⟩

theorem Verified.fault (d : Verified c observe) (term : completed c.workers.lowering.graph cfg = some t)
    (failed : t.text = .error why) (env : d.body.environment = false ∨ environment = true)
    (body : worker d.body.input = .ok t.worker) :
    run c.graph cfg = .error why ∧ d.body.execute true environment worker = .ok .failure := by
  have original := (c.reports cfg).trans ((Wrapper.reported term).trans failed)
  obtain ⟨out,spec,result⟩ := d.caller term env body
  simp only [original,expected,Except.ok.injEq] at spec
  exact ⟨original,spec ▸ result⟩

/-- Bind the parsed wrapper to both public compiler commands. The
invocation supplies a configuration accepted by the actual parser. -/
theorem Verified.invocation (d : Verified c mode_) (route : flags? p args = some flags)
    (input : RunOptions.parse {} flags = .ok cfg) (selected : observe || Vive.Compiler.Service.selected p)
    (term : completed c.workers.lowering.graph cfg = some t)
    (env : d.body.environment = false ∨ environment = true) (body : worker d.body.input = .ok t.worker) :
    Vive.Compiler.executable p observe policy ts opts = .ok c.unit ∧ d.text ∈ c.unit.definitions ∧
      ∃ output, expected mode_ (Vive.Compiler.reference p args) = .ok output ∧ d.body.execute true environment worker = .ok output := by
  refine ⟨c.executable selected,d.toImage.definition,?_⟩
  rw [c.reference route,input]
  change ∃ output, expected mode_ (run c.workers.lowering.graph cfg) = .ok output ∧ _
  rw [←c.reports cfg]
  exact d.caller term env body

end Vive.Compiler.Service.Wrapper
