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

theorem initial (h : prepare work env ext ts = .ok checker) : Mono checker.problem := by
  have p := (Headers.prepared h).same
  exact ⟨congrArg Problem.binder? p,congrArg Problem.needs p⟩

theorem installed (h : Building q z) (mono : Mono q) : Mono z :=
  ⟨h.carries.binder.trans mono.1,h.needs.trans mono.2⟩

theorem closed (h : Parser.Reads solveConstraints q () z) (mono : Mono q) : Mono z :=
  ⟨((Persistence.solve_keeps.success h).carries.binder).trans mono.1,(ordinary_needs mono.1 h).trans mono.2⟩

theorem shared (h : Setup.Computes work env ext ts rows z) : Mono z := by
  obtain ⟨_,_,prep,inst,solve⟩ := h
  have start_ := installed ((Persistence.privateInputs_keep _).building inst) (initial prep)
  obtain ⟨mid,gen,done_⟩ := (Group.stages ..).mp solve
  have p := Relates.array_mapM work infer (fun w _ => Persistence.infer_keeps w)
  exact closed done_ (installed (p.success gen) start_)

end ViveProofs.Inference.Bodies.Finalization
