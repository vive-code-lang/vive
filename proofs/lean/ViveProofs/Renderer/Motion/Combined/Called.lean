-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Combined
import ViveProofs.Renderer.Motion.Called
import ViveProofs.Renderer.Peeling.Called

/-! Compare mixed-profile calls through a validated intermediate
    unit. Peeling preserves all cells and motion projects the
    additional private cells. Neither pass changes request order. -/
namespace ViveProofs.Renderer.Motion
namespace Combined
open Vive.C.Scalar
open Vive.C.Scalar.Scoped (frame)
open Vive.C.Scalar.Motion.Combined (Units unit)
variable {h m c : Worker} {xs ys : List String}

theorem ready (peel : Vive.C.Scalar.Peeling.Pair m c) (valid : Inputs c args) : Inputs m args := by
  simpa only [Inputs,Vive.C.Scalar.Motion.Input,peel.params] using valid

private theorem view (peel : Vive.C.Scalar.Peeling.Pair m c) : frame h m = frame h c := by
  unfold frame Worker.address Worker.vars
  rw [peel.params,peel.locals]

theorem called_iff (link : Units xs ys) (hot : Worker.resolve xs sym = some h) (cold : Worker.resolve ys sym = some c)
    (init : Inputs c vals) :
    (∃ n, Program.invoke ys sym n (c.storage vals) = .returned ok dest) ↔
      ∃ store, (frame h c).cut store = dest ∧ ∃ n, Program.invoke xs sym n (h.storage vals) = .returned ok store := by
  obtain ⟨mid,motion,peel⟩ := unit link
  obtain ⟨m,found,⟨p⟩⟩ := Profiles.resolve peel cold
  have eq := Motion.called_iff (ok := ok) (dest := dest) motion hot found (ready p init)
  rw [view p,←Peeling.cells p] at eq
  exact (Peeling.called_iff peel cold (Peeling.storage c vals)).symm.trans eq

theorem no_undefined (link : Units xs ys) (hot : Worker.resolve xs sym = some h) (cold : Worker.resolve ys sym = some c)
    (init : Inputs c vals) (safe : ∀ n, Program.invoke ys sym n (c.storage vals) ≠ .undefined) :
    Program.invoke xs sym n (h.storage vals) ≠ .undefined := by
  obtain ⟨mid,motion,peel⟩ := unit link
  obtain ⟨m,found,⟨p⟩⟩ := Profiles.resolve peel cold
  apply Motion.no_undefined motion hot found (ready p init)
  rw [←Peeling.cells p]
  exact fun _ => Peeling.no_undefined peel cold (Peeling.storage c vals) safe

theorem linked_iff (link : Units xs ys) (hot : Worker.resolve xs sym = some h) (cold : Worker.resolve ys sym = some c)
    (init : Inputs c vals) :
    Foreign.Execution ys host (Program.start ys sym (c.storage vals)) st ok dest final ↔
      ∃ store, (frame h c).cut store = dest ∧
        Foreign.Execution xs host (Program.start xs sym (h.storage vals)) st ok store final := by
  obtain ⟨mid,motion,peel⟩ := unit link
  obtain ⟨m,found,⟨p⟩⟩ := Profiles.resolve peel cold
  have eq := Motion.linked_iff (host := host) (ok := ok) (dest := dest) (st := st) (final := final)
    motion hot found (ready p init)
  rw [view p,←Peeling.cells p] at eq
  exact (Peeling.linked_iff peel cold (Peeling.storage c vals)).symm.trans eq

end Combined

end ViveProofs.Renderer.Motion
