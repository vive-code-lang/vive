-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Prototypes.Queue
import ViveProofs.Effects.Package.Headers.Header
import ViveProofs.Effects.Package.Preparation.Stages
import ViveProofs.Inference.Package.Implementation.Checked

/-! Every redundant prototype in a successful package agrees with
    the final parameter types, modes, result and declared loan positions.
    Its labels only interpret its own positional requirements. -/
namespace ViveProofs.Effects.Package.Prototypes
open Vive.Surface Vive.Surface.Package
open ViveProofs.Surface.Rewrite (bind_ok)
open Inference.Package.Implementation (Matches implementation_iff)

def Agrees (s : Scope) (env : TypeEnv) (p : Prototype) :=
  let k := memberName p.owner.package p.owner.name p.member.name.text
  ∃ declared actual, Headers.Header s p.owner p.member declared ∧ env.signatures[k]? = some actual ∧
    Matches p.member declared actual (env.residentInputs.getD k #[])

theorem check_iff : Prototype.check s env p = .ok () ↔ Agrees s env p := by
  simp only [Prototype.check,Agrees,bind_ok,Headers.resolved_iff,implementation_iff,exists_and_left]

theorem checks {ps : Array Prototype} : ps.forM (Prototype.check s env) = .ok () ↔ ∀ p ∈ ps, Agrees s env p := by
  unfold Array.forM
  rw [←Array.foldlM_toList]
  simp only [←Array.mem_toList]
  generalize ps.toList = list
  induction list with
  | nil => simp [pure,Except.pure]
  | cons x xs ih =>
    rw [List.foldlM_cons,bind_ok,List.forall_mem_cons,←check_iff]
    exact ⟨fun ⟨_,one,rest⟩ => ⟨one,ih.mp rest⟩,fun ⟨one,rest⟩ => ⟨(),one,ih.mpr rest⟩⟩

theorem excluded (src : Candidate m d f) : d ∉ (bodies m u).declarations := by
  simp [mem_body,keep,candidate_iff.mpr src]

theorem checked (run : Preparation.Run i provider retain deps t out) (src : Original i m file d f) :
    ∃ r, f.result = some r ∧ Collection.Typed f ∧ Agrees i.scope t.checked.env (provided m file d f r) := by
  obtain ⟨r,ret,typed,mem⟩ := enqueued run.localUnits src
  exact ⟨r,ret,typed,checks.mp run.prototypes _ mem⟩

theorem prepared (ok : prepare i provider retain deps = .ok out) :
    ∃ t, Preparation.Run i provider retain deps t out ∧
      ∀ m file d f, Original i m file d f →
        ∃ r, f.result = some r ∧ Collection.Typed f ∧ Agrees i.scope t.checked.env (provided m file d f r) := by
  obtain ⟨_,run⟩ := Preparation.stages ok
  exact ⟨_,run,fun _ _ _ _ => checked run⟩

end ViveProofs.Effects.Package.Prototypes
