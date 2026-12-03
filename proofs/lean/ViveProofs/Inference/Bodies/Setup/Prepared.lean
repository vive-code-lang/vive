-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Setup.World
import ViveProofs.Inference.Bodies.Setup.Covered
import ViveProofs.Inference.Headers.Principal

/-! Shared preparation starts with empty body constraints and
    lexical scope. Every known anchor in the entering forest
    belongs to a source or imported declaration position. -/
namespace ViveProofs.Inference.Bodies.Setup
open Vive.Surface Vive.Surface.Elaboration Unification

variable {checker : BodyChecker} {work : Array Work} {ts : Headers.Templates}
  {env : TypeEnv} {ext : Std.HashSet String} {z : Problem}

theorem answers {answer : Answer} (proof : Headers.Supplies work env ts answer)
    (prep : prepare work env ext ts = .ok checker) (load : privateInputs (Headers.declarations work) checker.problem = .ok () z) :
    Known z = answer := by
  funext a t
  exact propext (proof prep load a t)

theorem Installation.signatures (h : Installation q z) : z.signatures = q.signatures := by rw [h.state]

theorem Installation.allocated (h : Installation q z) (cat : Headers.Catalog q) : Allocated z := by
  unfold Allocated
  rw [h.signatures,h.size]
  exact cat.headers

variable (prep : prepare work env ext ts = .ok checker) (inst : Installation checker.problem z)
include prep inst

theorem background : Headers.background z = Headers.background (Headers.start env ext ts) := by
  rw [inst.state]
  exact (Headers.prepared prep).same

theorem environment : z.env = env := by
  have eq := congrArg Problem.env (background prep inst)
  exact eq

theorem templates : z.templates = ts := by
  have eq := congrArg Problem.templates (background prep inst)
  exact eq

theorem settled : z.pending.isEmpty := by
  have eq := congrArg Problem.pending (background prep inst)
  change z.pending = {} at eq
  simp [eq]

theorem fresh : FreshBody z := by
  have same := background prep inst
  have binder := congrArg Problem.binder? same
  have req := congrArg Problem.needs same
  have checks := congrArg Problem.constraints same
  have hints := congrArg Problem.defaults same
  exact ⟨binder,req,checks,hints⟩

theorem allocated : Allocated z := inst.allocated (Headers.prepared prep).catalog

omit prep inst in
def OrdinaryAnswers (env : TypeEnv) (answer : Answer) := Ordinary env boolTy ∧ ∀ a t, answer a t → Ordinary env t

theorem ready (distinct : Distinct work) {answer : Answer} (ans : Known z = answer)
    (plain : OrdinaryAnswers env answer) : Ready z := by
  have type_ := environment prep inst
  refine ⟨inst.valid,type_.symm ▸ plain.1,?_,?_⟩
  · intro i t hit
    have b := bound z.store hit
    rw [inst.size] at b
    obtain ⟨a,found⟩ := (covered prep distinct).address b
    have known_ := (inst.known _ found _).mpr hit
    rw [ans] at known_
    exact type_.symm ▸ plain.2 a t known_
  · have emp := congrArg Problem.locals (background prep inst)
    change z.locals = {} at emp
    simp [emp]

theorem row {k : String} (has : Headers.planned work env k = some plan) :
    ∃ sig, z.signatures[k]? = some sig ∧ Headers.layout checker.problem.store sig = plan := by
  rw [←(Headers.prepared prep).rows] at has
  rw [inst.signatures]
  exact Option.map_eq_some.mp has

end ViveProofs.Inference.Bodies.Setup
