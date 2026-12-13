-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Imports
import ViveProofs.Compiler.ByteLiterals.Native

/-! 
# Byte literal elaboration, reference memory and native declarations

The production decoder and local binder implement the source payload
and its first matching descriptor. The interner deduplicates by payload
in declaration order. A linked package's initial literal descriptors
reference that exact data in the host's region array. The native
initializer of an inline literal encodes the same bytes using
fixed-width octal escapes. A linked declaration names the array and
its extent. The declaration alone gives no evidence of its contents. -/
namespace ViveProofs.Compiler.ByteLiterals
open Vive.Core

/-- Package linking shares the pool across all linked units. -/
theorem linked_package (h : Vive.Compiler.Package.link units = .ok p) : Linked p := by
  unfold Vive.Compiler.Package.link Vive.Compiler.Package.Unit.link at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases Except.ok.inj h
      exact linked _

open Vive.Core.Reference

/-- The exact spelling-to-load guarantee when elaboration retains its
    bound descriptors in the procedure locals. The destination receives
    the source byte at the chosen offset, with the ordinary refusal at
    every out-of-range offset. -/
theorem source_load
    (bound : (ByteLiterals.decode text).map (fun data => ByteLiterals.bind before data loc) = .ok (name, after))
    (member : q ∈ p.procs) (retained : ∀ s ∈ after, s ∈ q.decl.locals) :
    let proc := relocate (finalPool p) q
    ∃ data : Payload, Grammar.ByteLiterals.Literal text data.toList ∧
      ∃ (j : Nat) (slot : Slot), proc.decl.locals[j]? = some slot ∧ slot.name = name ∧
        proc ∈ (ByteLiterals.intern p).procs ∧
        ∀ m, Loaded (ByteLiterals.intern p) m → ∀ policy (args : Slots) (i : UInt64) dst,
          runOp policy (entrySlots proc args) m (.byteLoad dst (args.size+j) (.lit i) .u8) =
            .ok (loadResult data i.toNat dst (entrySlots proc args) m) := by
  obtain ⟨j,slot,b,at_,named,lit,_,valid⟩ := bound_slot bound retained
  let pool := finalPool p
  refine ⟨b.data,valid,j,reindex pool slot,?_,?_,?_,?_⟩
  · simp [relocate, pool, at_]
  · simpa [reindex, lit] using named
  · rw [intern_eq]
    exact List.mem_map.mpr ⟨q,member,rfl⟩
  · intro m loaded policy args i dst
    exact (intern_load p member at_ lit loaded args i).2

end ViveProofs.Compiler.ByteLiterals
