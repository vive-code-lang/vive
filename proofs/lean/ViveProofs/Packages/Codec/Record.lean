-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Frame
import ViveProofs.Packages.Codec.Normalize
import ViveProofs.Packages.Codec.Type

namespace ViveProofs.Packages.Codec
open Lean Vive.Core

instance : Roundtrip Ty := ⟨type_roundtrip⟩
instance : Payload Ty := ⟨type_present⟩

instance : Roundtrip Field := ⟨fun x => by restore_fields⟩
instance : Roundtrip HostOwnedBinding := ⟨fun x => by restore_fields⟩
instance : Payload HostOwnedBinding := ⟨fun _ h => by cases h⟩
instance : Roundtrip StorageAllocator := ⟨fun x => by restore_fields⟩
instance : Payload StorageAllocator := ⟨fun _ h => by cases h⟩
instance : Roundtrip ValueUse := ⟨fun x => by cases x <;> rfl⟩
instance : Roundtrip MethodMode := ⟨fun x => by cases x <;> rfl⟩

attribute [local simp] lookup_optional optional_default List.lookup_append

set_option maxHeartbeats 800000 in
theorem record_roundtrip (r : Record) : fromJson? (toJson r) = .ok r := by restore_fields

instance : Roundtrip Record := ⟨record_roundtrip⟩

end ViveProofs.Packages.Codec
