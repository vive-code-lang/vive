-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Prototypes.Checked
import ViveProofs.Effects.Package.Prototypes.Index

/-! Declaration-only witnesses for shared package procedures.
    No checked prototype occupies the implementation’s physical key,
    and each declaration constrains the final callable contract. -/
namespace ViveProofs.Effects.Package.Prototypes
open Vive.Surface Vive.Surface.Package

structure Reconciled (i : Inputs) (t : Preparation.Stages) (deps : Frame.Callables) : Prop where
  declarations : ∀ m file d f, Original i m file d f →
    ∃ r, f.result = some r ∧ Collection.Typed f ∧ Agrees i.scope t.checked.env (provided m file d f r)
  definitions : ∀ c, Claims.Implements i c →
    ∃ p d, t.checked.pipeline = some p ∧ Claims.Issued i t.imported.env deps c d ∧ Protected p.checked d.name.text

theorem input_prototypes (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) inputs)
    (run : prepare inputs provider retain deps = .ok out) :
    ∃ t, Preparation.Run inputs provider retain deps t out ∧ Reconciled inputs t deps := by
  obtain ⟨_,_,cap⟩ := Manifest.input_files read
  obtain ⟨t,pass,prototypes⟩ := prepared run
  exact ⟨t,pass,prototypes,fun _ => implementation cap pass⟩

end ViveProofs.Effects.Package.Prototypes
