-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.Source

/-! Each prefix of the selected physical C graph avoids undefined
    operations. A relational host may select either promised exit. -/
namespace ViveProofs.Renderer.Peeling
open Vive.Core Native
open Vive.C.Scalar Vive.C.Scalar.Peeling
open Vive.C.Scalar.Preprocessor (Macros speed)
open Vive.Compiler.Rendered.Peeling (Closed Open)
open Native.ScalarC.Hosted (Supplies catalog)
variable {service : Vive.C.Scalar.Foreign.Host σ} {hot cold : Vive.C.TranslationUnit}

abbrev PhysicalPrefix (u : Vive.C.TranslationUnit) (service : Vive.C.Scalar.Foreign.Host σ) :=
  Hosted.PrefixWith u service (Worker.physical u.definitions)

private theorem physical_prefix (h : PhysicalPrefix u service first st last final) :
    Hosted.Prefix u service (Control.logical first) st (Control.logical last) final := by
  induction h with
  | empty => exact .empty
  | step one _ more => exact .step (by rw [Control.effect]; exact Control.forward one) more

private theorem simulated (u : Units hot.definitions cold.definitions) (walk : Hosted.Prefix hot service first st last final)
    (typed : Typed first) (rel : Related first next) :
    ∃ dest, Hosted.Prefix cold service next st dest final ∧ Related last dest := by
  induction walk generalizing next with
  | empty => exact ⟨next,.empty,rel⟩
  | step one _ ih =>
    have good := supplied (ready typed) one
    cases rel with
    | active p held stack =>
      have act := paired u p stack typed.1 held
      generalize hc : Vive.C.Scalar.Foreign.effect cold.definitions _ _ _ = val at act
      cases act with
      | once direct =>
        obtain ⟨_,run_,after_⟩ := forward direct one
        obtain ⟨out,more,link⟩ := ih good after_
        exact ⟨out,.step (hc.symm ▸ run_) more,link⟩
      | twice both =>
        obtain ⟨_,run_,after_⟩ := forward both one
        obtain ⟨out,more,link⟩ := ih good after_
        exact ⟨out,.step (.pure hc) (.step run_ more),link⟩

theorem closed_defined (c : Closed p l root) (init : Groups.Initial c.proof store args)
    (sized : Declared c.proof.image.root.worker store) (macros : Macros) :
    Target.call macros c.original (l.toModule.symbol root) n store ≠ .undefined := by
  have bound := Groups.defined c.proof init {} {}
  have warm : Program.invoke c.hot.definitions (l.toModule.symbol root) n store ≠ .undefined :=
    no_undefined c.paired (Groups.root_resolved _) sized bound
  simp only [Target.call,active]
  cases speed macros
  · simpa only [Control.invoke,ne_eq,Control.undefined,Bool.false_eq_true,↓reduceIte] using bound n
  · simpa only [Control.invoke,ne_eq,Control.undefined,↓reduceIte] using warm

theorem hosted_defined (c : Open p l root) (init : Hosted.Initial c.proof store args)
    (sized : Declared c.proof.chain.image.root.worker store) (host : Supplies (catalog p) service)
    (chosen : Vive.C.Scalar.Preprocessor.active macros c.original = some u)
    (ran : PhysicalPrefix u service (Program.start u.definitions (l.toModule.symbol root) store (Worker.physical u.definitions)) st last final) :
    last ≠ .undefined := by
  have walk := physical_prefix ran
  rw [←Control.initial] at walk
  rw [active] at chosen
  intro bad
  rw [bad] at walk
  split at chosen
  · cases chosen
    have entry := Groups.root_resolved c.proof.chain.image
    obtain ⟨_,steps,ends⟩ := simulated c.paired walk (allocated c.paired entry sized) (initial c.paired _ _)
    cases ends
    exact Hosted.defined c.proof init host steps rfl
  · cases chosen
    exact Hosted.defined c.proof init host walk rfl

end ViveProofs.Renderer.Peeling
