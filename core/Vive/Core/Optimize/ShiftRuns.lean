-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.PatternSteps

/-! Lower an unsigned shift-to-zero counting loop to the bit length of its
    incoming word. Each omitted iteration writes only the word and a distinct
    accumulator. Entry through a retained interior label still executes normally. -/
namespace Vive.Core.ShiftRuns

private def Path (p : CheckedProc) (head first shiftPC bumpPC afterShift afterBump : Nat) :=
  (first = shiftPC ∧ p.DirectOrJump afterShift bumpPC ∧ p.DirectOrJump afterBump head) ∨
  (first = bumpPC ∧ p.DirectOrJump afterBump shiftPC ∧ p.DirectOrJump afterShift head)

private def path? (p : CheckedProc) (head first shiftPC bumpPC afterShift afterBump : Nat) :
    Option (PLift (Path p head first shiftPC bumpPC afterShift afterBump)) := do
  let s := p.followJump afterShift
  let b := p.followJump afterBump
  if h : first = shiftPC ∧ s.val = bumpPC ∧ b.val = head then
    return ⟨Or.inl ⟨h.1, h.2.1 ▸ s.property, h.2.2 ▸ b.property⟩⟩
  if h : first = bumpPC ∧ b.val = shiftPC ∧ s.val = head then
    return ⟨Or.inr ⟨h.1, h.2.1 ▸ b.property, h.2.2 ▸ s.property⟩⟩
  none

/-- Both orders of the two independent updates count the same iterations.
    The checked instructions and any intervening jump are part of the witness. -/
structure Loop (p : CheckedProc) (head : Nat) where
  word : Nat
  accumulator : Nat
  increment : UInt64
  finish : Nat
  first : Nat
  shiftPC : Nat
  bumpPC : Nat
  afterShift : Nat
  afterBump : Nat
  shiftNo : Nat
  bumpNo : Nat
  distinct : word ≠ accumulator
  test : p.code[head]? = some (.step (.cmp .eq (.reg word) (.lit 0)) finish first)
  shift : p.code[shiftPC]? = some (.step (.bin .shr word (.reg word) (.lit 1)) afterShift shiftNo)
  bump : p.code[bumpPC]? = some (.step (.bin .add accumulator (.reg accumulator) (.lit increment)) afterBump bumpNo)
  path : Path p head first shiftPC bumpPC afterShift afterBump

private def pair? (p : CheckedProc) (first : Nat) : Option (Nat × Nat) :=
  match p.code[first]? with
  | some (.step (.bin .shr ..) yes _) => some (first, (p.followJump yes).val)
  | some (.step (.bin .add ..) yes _) => some ((p.followJump yes).val, first)
  | _ => none

def find? (p : CheckedProc) (head : Nat) : Option (Loop p head) := do
  let ⟨.step (.cmp .eq (.reg x) (.lit 0)) finish first, test⟩ ← p.instruction? head | none
  let (shiftPC,bumpPC) ← pair? p first
  let ⟨.step (.bin .shr dst (.reg src) (.lit 1)) afterShift shiftNo, shift⟩ ← p.instruction? shiftPC | none
  let ⟨.step (.bin .add a (.reg fromSlot) (.lit d)) afterBump bumpNo, bump⟩ ← p.instruction? bumpPC | none
  if h : dst = x ∧ src = x ∧ fromSlot = a ∧ x ≠ a then
    let path ← path? p head first shiftPC bumpPC afterShift afterBump
    return { word := x, accumulator := a, increment := d, finish, first, shiftPC, bumpPC, afterShift, afterBump,
             shiftNo, bumpNo, distinct := h.2.2.2, test, shift := by simpa only [h.1,h.2.1] using shift,
             bump := by simpa only [h.2.2.1] using bump, path := path.down }
  none

end Vive.Core.ShiftRuns
