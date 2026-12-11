-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Headers
import ViveProofs.Inference.Headers.Cells

/-! The logical header records the authored parameter tokens, optional
    nominal annotations, modes and result. An inherited result closes
    an omitted return. Imported signatures supply closed slots. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

abbrev Formal := Token × Var × ParamMode
abbrev Parameter := Token × Option Ty × ParamMode

structure Plan where
  inputs : List Parameter
  result : Option Ty

def sourceParameter (env : TypeEnv) (p : ParamDecl) : Parameter :=
  (p.name, p.type.map (paramType env · p.mode), p.mode)

def sourceResult (env : TypeEnv) (w : Work) : Option Ty :=
  match w.function.result with
  | some t => some (env.resolve t)
  | none => env.signatures[w.decl.name.text]?.map FunctionType.result

def source (env : TypeEnv) (w : Work) : Plan :=
  ⟨w.function.params.toList.map (sourceParameter env), sourceResult env w⟩

def importedParameter (f : FunctionType) (p : (String × Ty) × Nat) : Parameter :=
  ((Site.atPosition 1 1).token p.1.1, some p.1.2, f.modes[p.2]?.getD .value)

def imported (f : FunctionType) : Plan :=
  ⟨f.params.zipIdx.toList.map (importedParameter f), some f.result⟩

def describe (s : Store) (p : Formal) : Parameter := (p.1, raw s p.2.1, p.2.2)
def layout (s : Store) (sig : Signature) : Plan :=
  ⟨sig.params.toList.map (describe s), raw s sig.result⟩

def vars (ps : List Formal) := ps.map (·.2.1)
def refs (sig : Signature) := vars sig.params.toList ++ [sig.result]

theorem Extends.describe (h : Extends s t) (allocated : Allocated s (vars ps)) :
    ps.map (Headers.describe t) = ps.map (Headers.describe s) :=
  List.map_congr_left fun p mem => by
    unfold Headers.describe
    rw [h.previous p.2.1 (allocated _ (List.mem_map.mpr ⟨p, mem, rfl⟩))]

theorem Extends.layout (h : Extends s t) (allocated : Allocated s (refs f)) :
    Headers.layout t f = Headers.layout s f := by
  unfold Headers.layout
  rw [h.describe (fun i hi => allocated i (List.mem_append_left _ hi)),
    h.previous _ (allocated f.result (by simp [refs]))]

inductive Chosen : Store → List Parameter → List Formal → Store → Prop where
  | nil : Chosen s [] [] s
  | cons (first : s.fresh ty = (i, u)) (rest : Chosen u fields slots t) :
      Chosen s ((name, ty, mode) :: fields) ((name, i, mode) :: slots) t

def Assigned (s : Store) (plan : Plan) (sig : Signature) (t : Store) :=
  ∃ middle, Chosen s plan.inputs sig.params.toList middle ∧ middle.fresh plan.result = (sig.result, t)

theorem Chosen.layout (h : Chosen s specs slots t) (frame : Frame s) :
    Segment s t (vars slots) ∧ slots.map (describe t) = specs := by
  induction h with
  | nil => exact ⟨.empty frame, rfl⟩
  | @cons i u fields slots t s name ty mode first _ ih =>
    have pick := frame.fresh ty
    rw [first] at pick
    obtain ⟨tail, exactTail⟩ := ih pick.1.frame
    have slot := (tail.extends_.previous i (pick.1.allocated i (by simp))).trans pick.2
    exact ⟨pick.1.append tail, by simp [describe, slot, exactTail]⟩

theorem Assigned.layout (h : Assigned s plan sig t) (frame : Frame s) :
    Segment s t (refs sig) ∧ Headers.layout t sig = plan := by
  obtain ⟨middle, args, result⟩ := h
  obtain ⟨first, fields⟩ := args.layout frame
  have last := first.frame.fresh plan.result
  rw [result] at last
  refine ⟨first.append last.1, ?_⟩
  unfold Headers.layout
  rw [last.1.extends_.describe first.allocated, fields, last.2]

end ViveProofs.Inference.Headers
