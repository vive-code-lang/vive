-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.World

/-! An ordinary actual's precheck consults an open parameter's
    lexical argument. Its only extra equation, presence of a direct
    name, already follows from typing that argument. -/
namespace ViveProofs.Inference.Bodies
open Vive.Surface Vive.Surface.Elaboration Unification

def Fits (env : TypeEnv) : Option Ty → Prop
  | none => ∀ t, env.isResource t = false
  | some t => Ordinary env t ∧ env.isResource t = false

theorem Copyable.fits (allowed : Copyable q i) (ready : Ready q) : Fits q.env (q.store.typeOf i).1 := by
  cases known_ : (q.store.typeOf i).1 with
  | none =>
    rcases allowed with all_|⟨t,force,_⟩
    · exact all_
    have hit := ((represents_model ready.valid).typeOf i t).mpr force
    rw [known_] at hit; cases hit
  | some t =>
    refine ⟨ready.anchors i t known_,?_⟩
    rcases allowed with all_|⟨u,force,no⟩
    · exact all_ _
    have hit := ((represents_model ready.valid).typeOf i u).mpr force
    rw [known_] at hit; cases hit; exact no

theorem same_type (hit : typeOf i q = .ok t z) : (q.store.typeOf i).1 = t :=
  (EStateM.Result.ok.inj hit).1

def admits (arg : Expr) (required : Option Ty) (names : Names) : Prop :=
  match required, arg with
  | none, .name t => (names t.text).isSome
  | _, _ => True

theorem unit (step : Change q z []) (models : ∀ σ, Model q.store σ → Model z.store σ) :
    Defines (unchanged Unit) q ctx (Rule.value fun _ => ()) (.ok () z) :=
  defines_value step models trivial (fun _ => rfl)

private theorem pass (step : Change q z []) (models : ∀ σ, Model q.store σ → Model z.store σ) :
    Defines (unchanged Unit) q ctx (Rule.test fun _ => True) (.ok () z) :=
  (unit (ctx := ctx) step models).congr (by simp [Rule.test,Rule.value])

private theorem keep (ready : Ready q) : Defines (unchanged Unit) q ctx (Rule.test fun _ => True) (.ok () q) :=
  pass (Change.quiet ready rfl rfl rfl) (fun _ h => h)

private theorem call (ready : Ready q) :
    Defines (unchanged Unit) q (named q) (Rule.test (fun _ => True))
      (Calls.checkValue (.call n args) none mode q) := by
  unfold Calls.checkValue
  dsimp only [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get]
  cases hit : q.signatures[n.text]? with
  | none => exact keep ready
  | some f =>
    obtain ⟨v,z,eq,step,preserve,good⟩ := typeOf_stable ready f.result
    have no : v.any q.env.isOutcome = false := by cases v <;> first | rfl | exact (good _ rfl).2
    simp only [EStateM.bind,eq,no,Bool.false_eq_true,↓reduceIte]
    exact pass step preserve

private theorem variable_ (ready : Ready q) (free : ∀ t, q.env.isResource t = false) :
    Defines (unchanged Unit) q (named q) (Rule.test (fun g => (g n.text).isSome))
      (Calls.checkValue (.name n) none mode q) := by
  simp [Calls.checkValue]
  refine Defines.congr (ctx := named q) (spec := (Rule.local n.text).then (Rule.value fun _ => ())) ?_ ?_
  · apply Defines.bind ready.captures (lookup_defines ready n)
    intro l z cs loc
    obtain ⟨v,u,eq,step,preserve,good⟩ := typeOf_stable loc.state.ready l.var
    change Defines _ _ _ _ (EStateM.bind (typeOf l.var) _ z)
    rw [EStateM.bind,eq]
    cases v with
    | none => exact unit step preserve
    | some t =>
      obtain ⟨⟨name,rfl⟩,_⟩ := good _ rfl
      have res := free (.named name)
      rw [←loc.state.same.env,←step.same.env] at res
      dsimp only [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get,pure, EStateM.pure]
      simp only [Bind.bind,EStateM.bind,EStateM.get,res,Bool.false_eq_true,↓reduceIte]
      exact unit step preserve
  · simp [Rule.local,Rule.then,Rule.value,Rule.test,Option.isSome_iff_exists,exists_and_right]

theorem precheck (ready : Ready q) (fits : Fits q.env required) :
    Defines (unchanged Unit) q (named q) (Rule.test (admits a required)) (Calls.checkValue a required mode q) := by
  cases required with
  | none =>
    cases a <;> first | exact call ready | exact variable_ ready fits | exact keep ready
  | some t =>
    unfold Calls.checkValue
    dsimp only [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get]
    simp only [fits.2,Bool.false_eq_true,↓reduceIte]
    exact keep ready

end ViveProofs.Inference.Bodies
