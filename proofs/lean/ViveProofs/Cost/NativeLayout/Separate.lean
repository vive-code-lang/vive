-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.NativeLayout.Slots
import Vive.Frontend.RecordForms

/-! A lexical repr-C product contains no vtable. Only the explicit open-interface form emits a vtable, on its own concrete declaration. -/
namespace ViveProofs.Cost.NativeLayout

open Vive.Core Vive.Core.Native

open Vive.Frontend

theorem field (source : RecordSource.Issued r) (product_ : r.reprC) : r.vtable = [] := by
  obtain ⟨_,_,_,_,_,h⟩ := source
  unfold RecordSource.declaration at h
  split at h
  · unfold RecordSource.vtable at h
    simp only [pure_bind] at h
    split at h <;> try contradiction
    obtain ⟨_,_,h⟩ := Result.bind_ok h
    cases h
    cases product_
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  split at h
  · obtain ⟨_,_,h⟩ := Result.bind_ok h
    cases h; rfl
  simp only [pure_bind] at h
  obtain ⟨⟨_,_⟩,_,h⟩ := Result.bind_ok h
  cases h; rfl

theorem Separate.perm (d : Separate rs) (same : List.Perm ts rs) : Separate ts := fun _ h=>d _ (same.subset h)

theorem Separate.modules (input : declarations ms = .ok d) : Separate d.program.records :=
  fun _ m h=>field (declarations_issued input _ m) h

theorem Separate.package (input : packageDeclarations ms imports = .ok (d,headers)) : Separate d.program.records :=
  fun _ m h=>field (package_issued input _ m) h

end ViveProofs.Cost.NativeLayout
