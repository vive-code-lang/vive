-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ReferenceFacts
import Vive.Core.Reference.Provider.ABI
import Vive.Core.Reference.Interleaving.Memory
import Vive.Core.Reference.Preparation

/-! A provider can write arbitrary fields inside its scoped mutable inputs.
    This is a contract on host behavior, not a claim about arbitrary C. -/
namespace Vive.Core.Reference.Provider
open Interleaving

def Writable (d : Proc) (args : Slots) (j : Nat) (v : ByteView) : Prop :=
  ∃ s, d.args[j]? = some s ∧ s.ty = .mutbytes ∧ s.live = true ∧ args[j]! = some (.byteView v)

def writes (d : Proc) (args : Slots) : Addresses :=
  fun r i => ∃ j v, Writable d args j v ∧ covers v r i

/-- A sequence of in-bounds writes. One-byte fields suffice to describe
    any change to a mutable view. Refusal may also have written bytes. -/
inductive Edits (d : Proc) (args : Slots) (before : Memory) : Memory → Prop where
  | empty : Edits d args before before
  | field (prior : Edits d args before m) (destination : Writable d args j v)
      (backed : valid m v) (fits : offset + layout.bytes ≤ v.length) :
      Edits d args before (RepeatedStores.writeField v m offset value layout)

theorem Edits.confined (changes : Edits d args before after) :
    Confined (writes d args) before after := by
  induction changes with
  | empty => exact .refl
  | field prior access backed fits ih =>
    exact ih.trans ((Interleaving.field _ backed fits).weaken fun _ _ covered => ⟨_,_,access,covered⟩)

theorem Edits.readonly (changes : Edits d args before after)
    (noWrites : ∀ s ∈ d.args, s.ty ≠ .mutbytes) : after = before := by
  cases changes with
  | empty => rfl
  | field _ access _ _ =>
    obtain ⟨s,decl,ty,_⟩ := access
    exact (noWrites s (List.mem_of_getElem? decl) ty).elim

def actualWrites (d : Proc) (positions : List Nat) (caller : Slots) : Addresses :=
  fun r i => ∃ (j k : Nat) (s : Slot) (v : ByteView), d.args[j]? = some s ∧ s.ty = .mutbytes ∧
    positions[j]? = some k ∧ caller[k]! = some (.byteView v) ∧ covers v r i

def ByteEdits (d : Proc) (ws : List CallWindow) :=
  ∀ w ∈ ws, d.args[w.position]!.ty = .mutbytes → w.stride = 1

instance : Decidable (ByteEdits d ws) := by unfold ByteEdits; infer_instance

/-- Compose the leaf's footprint with the caller's real argument
    permutation and any window preflight. -/
theorem confined_window (units : ByteEdits d windows) (prepared : prepareCall s args windows = .ok (some (actual,parents)))
    (edits : Confined (writes d actual) m n) : Confined (actualWrites d args s) m n := by
  apply edits.weaken
  rintro r i ⟨j,v,⟨slot,decl,ty,_,view⟩,hit⟩
  rw [CallInventory.value_eq_join] at view
  have live : actual[j]? = some (some (.byteView v)) := by
    cases found : actual[j]? <;> simp_all
  have bound := (Array.getElem?_eq_some_iff.mp live).1
  rw [prepare_size prepared] at bound
  have byte w (hit : w ∈ windows) (at_ : w.position = j) : w.stride ≤ 1 :=
    Nat.le_of_eq (units w hit (by simpa [at_,decl] using ty))
  obtain ⟨parent,read,part⟩ := prepare_byte_view prepared (getElem?_pos args j bound) live byte
  exact ⟨j,_,slot,parent,decl,ty,getElem?_pos args j bound,read,covers.inside part hit⟩

/-- The noncallback C boundary. An oracle must supply typed published
    fields and restrict its edits to the prepared mutable bytes. State
    external to Reference memory is governed by a separate effect contract. -/
structure Contract (shape : Payload) (d : Proc) (args : Slots) (m : Memory) (out : Effect) : Prop where
  frame : ∃ staged, Written shape d out.ok staged ∧ out.slots = commit d args staged out.ok
  edits : Edits d args m out.mem

end Vive.Core.Reference.Provider
