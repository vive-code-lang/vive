-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Record
import Vive.Compiler.Package.Image

namespace ViveProofs.Packages.Codec
open Vive.Core Lean
abbrev Image := Vive.Compiler.Package.Unit

instance : Roundtrip ProcInstance := ⟨fun x => by restore_fields⟩
instance : Payload ProcInstance := ⟨fun _ h => by cases h⟩
instance : Roundtrip ResidentCall := ⟨fun x => by restore_fields⟩
instance : Roundtrip InterfaceImpl := ⟨fun x => by restore_fields⟩
attribute [local simp] lookup_optional optional_default List.lookup_append

instance : Roundtrip MethodBinding := ⟨fun x => by restore_fields⟩
instance : Roundtrip ProcedureBindings := ⟨fun x => by restore_fields⟩

theorem method_roundtrip (m : MethodTable) : fromJson? (toJson m) = .ok m := Roundtrip.restored m

structure Claims (source restored : Image) : Prop where
  records : restored.records = source.records
  methods : restored.methods = source.methods
  residents : restored.residents = source.residents

theorem recovered (src : Image) (read : fromJson? (toJson src) = .ok result) : Claims src result := by
  conv at read => lhs; unpack_fields
  simp [field,Roundtrip.restored,List.lookup_cons] at read
  obtain ⟨_,_,rest⟩ := Result.bind_ok read
  obtain ⟨_,_,rest⟩ := Result.bind_ok rest
  obtain ⟨_,_,rest⟩ := Result.bind_ok rest
  cases rest
  exact ⟨rfl,rfl,rfl⟩

end ViveProofs.Packages.Codec
