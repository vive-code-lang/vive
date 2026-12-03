-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Profiles.Effects
import ViveProofs.Renderer.Control.Execution
import ViveProofs.Renderer.Hosted.Execution

/-! Physical prefixes with a relational service. The reverse
    simulation includes the state between two matching blocks,
    so both computations are safe up to every possible stop. -/
namespace ViveProofs.Renderer.Profiles
open Vive.C.Scalar
variable {service : Vive.C.Scalar.Foreign.Host σ} {a b : Vive.C.TranslationUnit} {rel : Relation} {out : Store → Store}

abbrev PhysicalPrefix (u : Vive.C.TranslationUnit) (service : Vive.C.Scalar.Foreign.Host σ) :=
  Hosted.PrefixWith u service (Worker.physical u.definitions)

theorem physical_prefix (h : PhysicalPrefix u service first st last final) :
    Hosted.Prefix u service (Control.logical first) st (Control.logical last) final := by
  induction h with
  | empty => exact .empty
  | step one _ more => exact .step (by rw [Control.effect]; exact Control.forward one) more

theorem advance (proof : System rel out a.definitions b.definitions) (walk : Hosted.Prefix a service first st last final)
    (start : rel first next) : ∃ dest, Hosted.Prefix b service next st dest final ∧ rel last dest := by
  induction walk generalizing next with
  | empty => exact ⟨next,.empty,start⟩
  | step one _ ih =>
    cases proof.inspect start with
    | active act =>
      generalize hc : Vive.C.Scalar.Foreign.effect b.definitions _ _ _ = val at act
      cases act with
      | once direct =>
        obtain ⟨_,run_,after_⟩ := forward direct one
        obtain ⟨out,more,link⟩ := ih after_
        exact ⟨out,.step (hc.symm ▸ run_) more,link⟩
      | twice both =>
        obtain ⟨_,run_,after_⟩ := forward both one
        obtain ⟨out,more,link⟩ := ih after_
        exact ⟨out,.step (.pure hc) (.step run_ more),link⟩

theorem retreat (proof : System rel out a.definitions b.definitions) (walk : Hosted.Prefix b service first st last final)
    (start : Sync rel out a.definitions b.definitions next first) :
    ∃ dest, Hosted.Prefix a service next st dest final ∧ Sync rel out a.definitions b.definitions dest last := by
  induction walk generalizing next with
  | empty => exact ⟨next,.empty,start⟩
  | step one _ ih =>
    cases start with
    | active act =>
      generalize Vive.C.Scalar.Foreign.effect b.definitions _ _ _ = val at act one
      cases act with
      | once direct =>
        obtain ⟨_,run_,after_⟩ := backward direct one
        obtain ⟨out,more,link⟩ := ih (proof.inspect after_)
        exact ⟨out,.step run_ more,link⟩
      | twice both =>
        cases one with
        | pure eq =>
          cases eq
          exact ih (.active (.once both))
        | query eq _ => cases eq

end ViveProofs.Renderer.Profiles
