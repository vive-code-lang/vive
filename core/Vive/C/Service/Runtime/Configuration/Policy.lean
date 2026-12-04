-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Configuration.Source
import Vive.C.Service.Body.Effect

/-!
# Allocation decisions under the parsed runtime policy

An untagged allocation consults the global failure bit. An
identified request additionally tests both unsigned words.
The row helper bounds the number of eight-byte cells by
SIZE_MAX before the allocator is called.
-/
namespace Vive.C.Service.Runtime.Configuration

open Vive.Runtime.Service (RunOptions)

def State.allows (s : State) : Option (UInt64 × UInt64) → Bool
  | none => !s.failAll
  | some (bank,epoch) => !s.failAll && !(s.denyIdentity && s.bank == bank && s.epoch == epoch)

theorem sameGrant (s : State) (key : Option (UInt64 × UInt64)) :
    s.allows key = Body.admits s.view key := by
  cases key with
  | none => simp [State.allows,State.view,Body.admits,Option.all]
  | some pair =>
    obtain ⟨b,e⟩ := pair
    apply Bool.eq_iff_iff.mpr
    cases known : s.denyIdentity <;> simp [State.allows,State.view,Body.admits,Option.all,known,UInt64.toNat_inj]
    by_cases hit : s.bank = b <;> simp [hit]

def State.row (s : State) (bank epoch count : UInt64) :=
  s.allows (some (bank,epoch)) && count.toNat ≤ (2^64-1)/8

theorem allowed (s : State) : s.row bank epoch count ↔
    Body.admits s.view (some (bank,epoch)) ∧ count.toNat * 8 < 2^64 := by
  have range_ : count.toNat ≤ (2^64-1)/8 ↔ count.toNat * 8 < 2^64 := by
    change count.toNat ≤ 2305843009213693951 ↔ count.toNat * 8 < 18446744073709551616
    omega
  simp only [State.row,sameGrant,Bool.and_eq_true,decide_eq_true_eq,range_]

theorem Certificate.policy (cert : Certificate src mode) (options : RunOptions.parse {} flags = .ok cfg) :
    ∃ s, process src mode prior flags = some s ∧
      (∀ tag, s.allows tag = Body.admits cfg tag) ∧
      ∀ bank epoch count, s.row bank epoch count ↔ Body.admits cfg (some (bank,epoch)) ∧ count.toNat * 8 < 2^64 := by
  obtain ⟨s,found,rfl⟩ := cert.success.mpr options
  exact ⟨s,found,sameGrant s,fun _ _ _ => allowed s⟩

end Vive.C.Service.Runtime.Configuration
