-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Setup.Source
import ViveProofs.Inference.Persistence.Rows

/-! The first shared solve starts with no rigid binder.
    Operand checks keep the empty numeric requirements
    when they read concrete scalar types. -/
namespace ViveProofs.Inference.Bodies.Finalization
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (Reads)
open ViveProofs.Effects.Generation (Relates)
open Persistence (Building)

def Mono (q : Problem) := q.binder? = none ∧ q.needs = {}

def PreservesMono (q z : Problem) := Mono q → Mono z

instance : Std.Refl PreservesMono := ⟨fun _ => id⟩
instance : Trans PreservesMono PreservesMono PreservesMono := ⟨fun a b h => b (a h)⟩

theorem initial (h : prepare work env ext ts = .ok checker) : Mono checker.problem := by
  have p := (Headers.prepared h).same
  exact ⟨congrArg Problem.binder? p,congrArg Problem.needs p⟩

theorem installed (h : Building q z) (mono : Mono q) : Mono z :=
  ⟨h.carries.binder.trans mono.1,h.needs.trans mono.2⟩

private theorem concrete {c : Constraint} (ok : c.checkType env none r t = .ok v) : v = r := by
  cases c <;> simp [Constraint.checkType] at ok <;> split at ok <;> cases ok <;> rfl

private theorem check (path c) : Relates PreservesMono (checkConstraint path c) := by
  constructor
  intro q x z h mono
  unfold Parser.Reads checkConstraint at h
  dsimp only at h
  rw [mono.1] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i need eq
      cases h
      exact ⟨rfl,(concrete eq).trans mono.2⟩

theorem closed (h : Parser.Reads solveConstraints q () z) (mono : Mono q) : Mono z := by
  have uses : Relates PreservesMono (checkUses q.constraints) := by
    apply Relates.array_fold
    rintro _ ⟨_,_⟩
    exact check ..
  unfold Parser.Reads solveConstraints at h
  split at h
  · cases h
  · exact uses.success h mono

theorem shared (h : Setup.Computes work env ext ts rows z) : Mono z := by
  obtain ⟨_,_,prep,inst,solve⟩ := h
  have start_ := installed ((Persistence.privateInputs_keep _).building inst) (initial prep)
  obtain ⟨mid,gen,done_⟩ := (Group.stages ..).mp solve
  have p := Relates.array_mapM work infer (fun w _ => Persistence.infer_keeps w)
  exact closed done_ (installed (p.success gen) start_)

end ViveProofs.Inference.Bodies.Finalization
