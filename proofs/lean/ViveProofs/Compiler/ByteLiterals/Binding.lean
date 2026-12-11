-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals
import ViveProofs.Grammar.ByteLiterals

/-! A source spelling enters a procedure through a local byte descriptor.
    Distinct spellings with equal bytes reuse the first such descriptor. -/
namespace ViveProofs.Compiler.ByteLiterals
open Vive.Core

/-- The local procedure descriptor for a previously unseen payload. -/
def descriptor (size : Nat) (data : Array UInt8) (location : String) : Slot :=
  { name := s!"(byte literal {size})", ty := .bytes, live := true,
    location := some location, byteSource := some (.literal {data}) }

def Carries (slot : Slot) (data : Array UInt8) :=
  ∃ b, slot.byteLiteral = some b ∧ b.linked = none ∧ b.data = data

private theorem carries_iff (slot : Slot) (data : Array UInt8) :
    slot.byteLiteral.any (fun b => b.linked.isNone && b.data == data) ↔ Carries slot data := by
  cases h : slot.byteLiteral <;> simp [Carries, h]

/-- Bind to the first existing slot with these bytes, or append a
    descriptor when the payload occurs for the first time. -/
inductive Binding (slots : Array Slot) (data : Array UInt8) (location : String) : String → Array Slot → Prop
  | reuse {before after : Array Slot} {slot : Slot} (split : slots = before.push slot ++ after)
      (first : ∀ s ∈ before, ¬ Carries s data) (present : Carries slot data) :
      Binding slots data location slot.name slots
  | fresh (missing : ∀ s ∈ slots, ¬ Carries s data) :
      Binding slots data location (descriptor slots.size data location).name
        (slots.push (descriptor slots.size data location))

private theorem reuse_iff (slots : Array Slot) (data : Array UInt8) :
    slots.find? (fun s => s.byteLiteral.any (fun b => b.linked.isNone && b.data == data)) = some slot ↔
      Carries slot data ∧ ∃ before after : Array Slot, slots = before.push slot ++ after ∧
        ∀ s ∈ before, ¬ Carries s data := by
  rw [Array.find?_eq_some_iff_append]
  simp only [Bool.not_eq_true', ←Bool.not_eq_true, carries_iff]

private theorem fresh_iff (slots : Array Slot) (data : Array UInt8) :
    slots.find? (fun s => s.byteLiteral.any (fun b => b.linked.isNone && b.data == data)) = none ↔ ∀ s ∈ slots, ¬ Carries s data := by
  rw [Array.find?_eq_none]
  simp only [carries_iff]

theorem bind_iff : ByteLiterals.bind slots data loc = (name, result) ↔ Binding slots data loc name result := by
  unfold ByteLiterals.bind
  constructor
  · intro eq
    split at eq
    · rename_i slot hit
      obtain ⟨present,pre,post,split,first⟩ := (reuse_iff slots data).mp hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .reuse split first present
    · rename_i miss
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .fresh ((fresh_iff slots data).mp miss)
  · intro step
    cases step with
    | reuse split first present => rw [(reuse_iff _ _).mpr ⟨present,_,_,split,first⟩]
    | fresh missing => rw [(fresh_iff _ _).mpr missing]; rfl

/-- A later occurrence of the same bytes reuses the selected name. -/
theorem Binding.rebound (h : Binding slots data loc name result) (later : String) :
    ByteLiterals.bind result data later = (name, result) := by
  apply bind_iff.mpr
  cases h with
  | reuse split first present => exact .reuse split first present
  | fresh missing =>
    exact .reuse Array.append_empty.symm missing ⟨{data},rfl,rfl,rfl⟩

theorem Binding.contains (h : Binding slots data loc name result) :
    ∃ slot ∈ result, slot.name = name ∧ Carries slot data := by
  cases h with
  | reuse split _ present => exact ⟨_,by rw [split]; simp, rfl, present⟩
  | fresh _ => exact ⟨_,by simp, rfl, {data},rfl,rfl,rfl⟩

/-- The literal elaborator decodes before binding. Selection of a slot
    therefore depends on the payload of the source spelling. -/
theorem source_binding :
    (ByteLiterals.decode text).map (fun bytes => ByteLiterals.bind slots bytes loc) = .ok (name, result) ↔
      ∃ bytes : Array UInt8, Grammar.ByteLiterals.Literal text bytes.toList ∧ Binding slots bytes loc name result := by
  simp only [←Grammar.ByteLiterals.decode_iff, ←bind_iff]
  cases ByteLiterals.decode text <;> simp [Except.map]

/-- Locate the selected descriptor among the retained procedure locals. -/
theorem bound_slot
    (bound : (ByteLiterals.decode text).map (fun data => ByteLiterals.bind before data loc) = .ok (name, after))
    (retained : ∀ s ∈ after, s ∈ (q : CheckedProc).decl.locals) :
    ∃ (j : Nat) (s : Slot) (b : ByteLiteral), q.decl.locals[j]? = some s ∧ s.name = name ∧
      s.byteLiteral = some b ∧ b.linked = none ∧ Grammar.ByteLiterals.Literal text b.data.toList := by
  obtain ⟨_,literal,step⟩ := source_binding.mp bound
  obtain ⟨slot,found,named,b,lit,plain,eq⟩ := step.contains
  obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp (retained slot found)
  exact ⟨j,slot,b,here,named,lit,plain,by rw [eq]; exact literal⟩

end ViveProofs.Compiler.ByteLiterals
