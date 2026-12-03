-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Group.Routes

/-!
# Numerical assumptions for a mixed group

Each reached definition only needs the host's result contract on
the primitives present in its own body. A reference host meets all
requirements. If every primitive has a unique result, the reference
profile also describes execution on any conforming platform. The
runtime header linkage applies the same contract to each selected
definition under the chosen methods.
-/

namespace ViveProofs.Renderer.Floating.Group

open Vive.Core Reference Native
open Native.FloatingC.Group (Member Image)
open Vive.C.Floating (Platform)
open Arithmetic.Floating (Prediction)
open Arithmetic.Floating.Sequence (Choose)

variable {p : Checked} {u : Vive.C.TranslationUnit} {links : Native.FloatingC.Group.Links p u} {f : Member p u}
variable {img : Image p name sym u links}

def Compatible (img : Image p name sym u links) (host : Platform) (choose : Choose) :=
  ∀ f ∈ img.members, ∃ model, Contract model choose ∧ Agrees f.worker model host

def Requires (img : Image p name sym u links) (host : Platform) :=
  ∀ f ∈ img.members, Renderer.Floating.Requires f.worker host

def Required (lib : Vive.C.Floating.Header.Library) (img : Image p name sym u links) (host : Vive.C.Floating.Header.Host) :=
  ∀ f ∈ img.members, Header.Required lib f.worker host

theorem linked (valid : lib.Valid) (h : Required lib img host) (order : Bool) : Requires img (lib.link order host) :=
  fun f mem => Header.required_link valid order (h f mem)

theorem Compatible.of_required (h : Requires img host) : Compatible img host Prediction.permitted :=
  fun f mem => (h f mem).witness

theorem Compatible.reference : Compatible img canonical Prediction.reference :=
  fun _ _ => ⟨canonical, reference_contract, fun _ _ _ => rfl⟩

theorem Compatible.raw (empty : img.primitives = []) : Compatible img host Prediction.reference := by
  intro f member
  refine ⟨canonical, reference_contract, ?_⟩
  intro p call used
  have op := img.contains member used
  rw [empty] at op
  contradiction

theorem Compatible.unique (one : img.singleResult) (requires : Requires img host) : Compatible img host Prediction.reference := by
  intro f member
  refine ⟨canonical, reference_contract, Agrees.unique ?_ (requires f member)⟩
  exact List.all_eq_true.mpr fun _ used => List.all_eq_true.mp one _ (img.contains member used)

end ViveProofs.Renderer.Floating.Group
