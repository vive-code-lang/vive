-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Transport.Import

/-! The logical reader retains the type tables produced by
    its initial decoding phase through every member import. -/
namespace ViveProofs.Inference.Package.Nominal
open Vive.Surface Vive.Surface.Package

open Vive.Core.Result (bind_ok)
open Std (HashSet)

structure Read (doc : Lean.Json) (m : Interface) : Prop where
  bindings : readNames doc "typeBindings" true = .ok m.typeBindings
  types : ∃ names, doc.getObjValAs? (List String) "public_types" = .ok names ∧
    readTable doc "types" (readDecl (HashSet.ofList names)) = .ok m.types

private theorem seed (run : baseFromApi doc = .ok m) : Read doc m := by
  unfold baseFromApi at run
  repeat' obtain ⟨_,_,run⟩ := bind_ok run
  cases run
  exact ⟨by assumption,_,by assumption,by assumption⟩

private theorem member {m : Interface} (run : m.readMember row = .ok out) : Read doc out ↔ Read doc m := by
  obtain ⟨_,_,put⟩ := bind_ok run
  obtain ⟨_,_,_,rfl⟩ := Signatures.Loading.inserted put
  constructor <;> intro h <;> exact ⟨h.bindings,h.types⟩

private theorem required {m : Interface} (run : m.readRequired row = .ok out) : Read doc out ↔ Read doc m := by
  obtain ⟨_,_,_,_,rfl⟩ := Signatures.required run
  constructor <;> intro h <;> exact ⟨h.bindings,h.types⟩

private theorem finalizer {m : Interface} (run : m.readFinalizer row = .ok out) : Read doc out ↔ Read doc m := by
  unfold Interface.readFinalizer at run
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨_,put,run⟩ := bind_ok run
  obtain ⟨_,_,_,rfl⟩ := Signatures.Loading.inserted put
  cases run
  constructor <;> intro h <;> exact ⟨h.bindings,h.types⟩

open Effects.Package.Transport (stable)

theorem tables (ok : Interface.fromApi doc = .ok m) : Read doc m := by
  obtain ⟨_,_,_,_,_,base,_,fs,_,defs,final⟩ := Signatures.Loading.read ok
  rw [stable (p := Read doc) _ finalizer final,stable (p := Read doc) _ required defs,stable (p := Read doc) _ member fs]
  exact seed base

end ViveProofs.Inference.Package.Nominal
