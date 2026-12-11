-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Adapter
import ViveProofs.Inference.Bodies.Replacements.Bounds

/-! Every report of the actual private worklist agrees
    with every typing of the source under its written
    declarations. For scalar positions the converse
    holds whenever the source has a typing. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (discover)
open Headers (specification declarations)
open Declarations (Proposal Compatible Conservative)
open Setup (Known)
open Discovery (Report)

theorem proposed : Proposed (lexical s) s work = Proposal s work := by
  unfold Proposed Proposal; rw [needs]

variable {work : Array Work} {env : TypeEnv} {ts : Headers.Templates} {checker : BodyChecker}
variable (prep : prepare work env ext ts = .ok checker) (form : Checking.Plain (specification work env ts) work r)
include prep form

theorem report (ref : Headers.reference checker.problem a = some i)
    (seen : Report (discover checker.problem (declarations work)) i t) :
    Declarations.Required (specification work env ts) work a t := by
  rw [←needs]
  exact reports prep (covers prep form) ref seen

theorem scalar_iff (compatible : Compatible (specification work env ts) work) (scalar : env.isScalar t)
    (ref : Headers.reference checker.problem a = some i) :
    Report (discover checker.problem (declarations work)) i t ↔ Declarations.Required (specification work env ts) work a t := by
  rw [←needs]
  exact scalar_with prep (covers prep form) (compatible_iff.mpr compatible) scalar ref

variable (read : privateInputs (declarations work) checker.problem = .ok () z)
include read

theorem conservative : Conservative (specification work env ts) work (Known z) := by
  have h := bounded prep (covers prep form) read
  exact ⟨h.written,proposed ▸ h.justified⟩

theorem supplied (compatible : Compatible (specification work env ts) work)
    (prop : Proposal (specification work env ts) work a t)
    (scalar : Headers.slot (specification work env ts).plans a = some none → env.isScalar t) : Known z a t := by
  rw [←proposed] at prop
  exact supplied_with prep (covers prep form) read (compatible_iff.mpr compatible) prop (fun k => Bool.or_eq_true_iff.mpr (.inl (scalar k)))

theorem installed_scalar (compatible : Compatible (specification work env ts) work) (s : env.isScalar t) :
    Known z a t ↔ Proposal (specification work env ts) work a t :=
  ⟨(conservative prep form read).justified a t,fun p => supplied prep form read compatible p (fun _ => s)⟩

end ViveProofs.Inference.Bodies.Replacements
