-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Unit
import ViveProofs.Renderer.Groups.Execution
import ViveProofs.Renderer.Groups.Extension
import ViveProofs.Renderer.Body

/-! The public caller observes one result from the complete program.
    In a defined isolated worker, supplying additional definitions
    preserves the result at every instruction budget. -/
namespace ViveProofs.Renderer.Groups
open Vive.Core Reference Native Reference.Machine
open Vive.C.Scalar
variable {p : Checked} {u : Vive.C.TranslationUnit} {notes : Typing.Notes} {root symbol : String}
variable {fuel : Nat} {store : Store} {w : Worker} {current : Vive.C.Scalar.Exit} {m : Memory}

theorem isolated (safe : w.run w.address fuel current ≠ .undefined) :
    (Program.run texts fuel (.running w current [])).view = w.run w.address fuel current := by
  induction fuel generalizing current with
  | zero => rfl
  | succ n ih =>
    rw [Worker.run] at safe ⊢
    rw [Program.run]
    cases found : w.fetch current.label with
    | none => simp [Worker.step,found] at safe
    | some block =>
      cases block with
      | call _ => simp [Worker.step,found] at safe
      | ret ok =>
        simp only [Worker.step,Program.step,found,Program.finish]
        cases n <;> rfl
      | transfer f =>
        cases out : f.exec w.address current.store with
        | none => simp [Worker.step,found,out] at safe
        | some next =>
          simp only [Worker.step,Program.step,found,out] at safe ⊢
          exact ih safe

private theorem shared (g : ScalarC.Group.Image p root symbol u notes) (agrees : Agreement g m step target) :
    Workers.Agreement g.root.worker g.root.worker.address m step target.view ∧ Workers.Publishes g.root.proc step := by
  cases target with
  | undefined => contradiction
  | running _ _ _ =>
    refine ⟨agrees,?_⟩
    rintro _ _ _ eq
    rw [agrees] at eq
    cases eq
  | returned ok out =>
    obtain ⟨slots,rfl,same,present⟩ := agrees
    refine ⟨⟨slots,rfl,same⟩,?_⟩
    rintro _ _ _ eq
    cases eq
    exact present

def represent : ScalarC.Bodies p root symbol u q w → Slots → Slots
  | .isolated body => Body.represent body
  | .linked .. => id

theorem parameter (proof : ScalarC.Bodies p root symbol u q w) (formal : i < q.decl.args.length) :
    (represent proof slots)[i]? = slots[i]? := by
  cases proof with
  | isolated body => exact Body.parameter body formal
  | linked => rfl

/-- Execute the root in its actual C unit. The public return relation
    includes the status and every live parameter. -/
theorem unit_result (img : ScalarC.UnitImage p root symbol u) (typed : Typing.WellTyped p root notes)
    (has : Workers.Initialized img.proc (entrySlots img.proc args))
    (cells : Workers.Aligned img.definition.worker img.definition.worker.address store (entrySlots img.proc args)) (fuel : Nat) :
    Workers.AgreementFor (represent img.certificate) img.definition.worker img.definition.worker.address m
      (exec p policy fuel (frame img.proc args) [] m)
      (Program.inUnit u.definitions img.definition.worker fuel store) ∧
      Workers.Publishes img.proc (exec p policy fuel (frame img.proc args) [] m) := by
  cases img.certificate with
  | isolated check =>
    let single : ScalarC.BodyImage p root symbol u := img.withRules check
    obtain ⟨ok,pub⟩ := Body.validated_result (policy := policy) (m := m) single typed (Workers.indexed single).distinct has cells fuel
    let w := img.definition.worker
    have agree : Workers.AgreementFor (Body.represent check) w w.address m (exec p policy fuel (frame img.proc args) [] m)
        (w.run w.address fuel ⟨w.entry,store⟩) := by
      simpa only [single,ScalarC.Image.withRules,runWorker,img.definition.parsed] using ok
    have safe : w.run w.address fuel ⟨w.entry,store⟩ ≠ .undefined := by
      intro bad
      rw [bad] at agree
      exact agree
    rw [Program.inUnit,isolated safe]
    exact ⟨agree,pub⟩
  | linked group typed_ src dst =>
    simp only [represent]
    rw [←src] at has cells ⊢
    rw [←dst] at cells ⊢
    have result := shared group (validated_result (policy := policy) (m := m) group typed_ has cells fuel)
    simpa only [Program.inUnit,Program.invoke,Program.start,root_resolved group] using result

end ViveProofs.Renderer.Groups
