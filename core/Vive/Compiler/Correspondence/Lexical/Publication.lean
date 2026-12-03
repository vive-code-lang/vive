-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Shape
import Vive.Compiler.Correspondence.Regions.Reference

/-! A copyable procedure publishes every word of its result consecutively.
    Refusal leaves all of those positions vacant. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

def emitted (i width : Nat) (answer : Option Packet) (slots : Slots) :=
  (∀ ws ∈ answer, ws.length = width) ∧
    ∀ j, j < width → slots[i+j]? = some (((answer.getD [])[j]?).map Value.word)

def published (i : Nat) (shape : Shape) (answer : Option Packet) (slots : Slots) :=
  emitted i shape.width answer slots ∧ ∀ ws ∈ answer, shape.contains ws

def produced (i : Nat) (range : Shape) (answer : Option UInt64) (slots : Slots) :=
  slots[i]? = some (answer.map Value.word) ∧ ∀ w ∈ answer, range.contains [w]

theorem emitted.unique (a : emitted i width xs slots) (b : emitted i width ys slots) (flag : xs.isSome = ys.isSome) :
    xs = ys := by
  cases xs <;> cases ys <;> simp_all only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,Bool.true_eq_false,Option.some.injEq]
  rename_i x y
  have hx := a.1 x rfl
  have hy := b.1 y rfl
  apply List.ext_getElem (hx.trans hy.symm)
  intro n l r
  have eq := (a.2 n (by omega)).symm.trans (b.2 n (by omega))
  simpa [l,r] using eq

theorem emitted.one (h : emitted i 1 answer slots) : ∃ x : Option UInt64, answer = Packet.atom x := by
  cases answer with
  | none => exact ⟨none,rfl⟩
  | some ws =>
    have len := h.1 ws rfl
    rcases ws with _|⟨w,_|⟨x,xs⟩⟩ <;> try simp at len
    exact ⟨some w,rfl⟩

@[simp] theorem emitted_atom : emitted i 1 (Packet.atom v) slots ↔ slots[i]? = some (v.map Value.word) := by
  constructor
  · intro h; have t := h.2 0 (by omega)
    cases v <;> simpa using t
  · intro h
    refine ⟨by cases v <;> simp,?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    cases v <;> simpa using h

theorem published_atom (one : shape.width = 1) : published i shape (Packet.atom v) slots ↔ produced i shape v slots := by
  simp only [published,one,emitted_atom,produced]
  cases v <;> simp

def vacant (slots : Slots) (indices : List Nat) := ∀ i ∈ indices, slots[i]? = some none

theorem vacant.published (fresh : vacant slots (List.range' i shape.width)) : published i shape none slots := by
  refine ⟨⟨by simp,fun j hj => ?_⟩,by simp⟩
  simpa using fresh (i+j) (by simp; omega)

end Vive.Compiler.Correspondence.Lexical
