-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.Source
import ViveProofs.Renderer.Profiles.Safety

/-! Each prefix of the selected physical C graph avoids undefined
    operations. A relational host may select either promised exit. -/
namespace ViveProofs.Renderer.Peeling
open Vive.Core Native
open Vive.C.Scalar Vive.C.Scalar.Peeling
open Vive.C.Scalar.Preprocessor (Macros speed)
open Vive.Compiler.Rendered.Peeling (Closed Open)
open Native.ScalarC.Hosted (Supplies catalog)
variable {service : Vive.C.Scalar.Foreign.Host σ} {hot cold : Vive.C.TranslationUnit}

export Profiles (PhysicalPrefix)
open Profiles (physical_prefix)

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
    obtain ⟨_,steps,_,ends⟩ := Profiles.advance (system c.paired) walk ⟨allocated c.paired entry sized,initial c.paired _ _⟩
    cases ends
    exact Hosted.defined c.proof init host steps rfl
  · cases chosen
    exact Hosted.defined c.proof init host walk rfl

end ViveProofs.Renderer.Peeling
