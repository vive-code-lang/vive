-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Payload

/-! An octet slice requires initialized byte values inside its own
    endpoints. The rest of its backing array is unrestricted. -/
namespace Vive.Core.Reference.Library.Collection

namespace Octets

def byte : Value → UInt8 | .octet v => v | _ => 0
def initialized : Value → Bool | .octet _ => true | _ => false
theorem original (h : initialized v) : Value.octet (byte v)=v := by cases v <;> first | contradiction | rfl
def Valid (s : Subarray Value) := ∀ i : Fin s.size, initialized (s[i.val])
instance (s : Subarray Value) : Decidable (Valid s) := inferInstanceAs (Decidable (∀ i : Fin s.size, initialized (s[i.val])=true))
def at_ (s : Subarray Value) (i : Nat) := byte ((s[i]?).getD default)
theorem Valid.at_ (v : Valid s) (h : i<s.size) : s[i]?=some (.octet (at_ s i)) := by
  unfold Octets.at_
  rw [getElem?_pos s i h,Option.getD_some,original (v ⟨i,h⟩)]
theorem Valid.read (v : Valid s) (h : i<s.size) : s.array[s.start+i]?=some (.octet (Octets.at_ s i)) := by
  have le := s.stop_le_array_size
  have fits : s.start+i<s.array.size := by unfold Subarray.size at h; omega
  have e := v.at_ h
  rw [getElem?_pos s i h] at e
  rw [getElem?_pos s.array (s.start+i) fits]; exact e
theorem blank : Valid (#[] : Array Value).toSubarray := by intro i; exact Fin.elim0 i
theorem projected {s : Subarray Value} {xs : Array UInt8} (eq : s.array=xs.map Value.octet) : Valid s := by
  intro i
  have h : s.start+i.val<s.array.size := by have := s.stop_le_array_size; have := i.isLt; unfold Subarray.size at this; omega
  change initialized (s.array[s.start+i.val]) = true
  simp [eq,initialized]
theorem encoded (xs : Array UInt8) : Valid (xs.map Value.octet).toSubarray :=
  projected (xs:=xs) (by simp [Array.toSubarray])

abbrev Buffer := {xs : Array Value // Valid xs.toSubarray}
abbrev View := {s : Subarray Value // Valid s}
def buffer (xs : Array UInt8) : Buffer := ⟨_,encoded xs⟩
end Octets

end Vive.Core.Reference.Library.Collection
