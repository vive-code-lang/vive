-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Clone.Stream

/-! Exact control operations and source-row counts in the generic
    reifier. A key update can insert one extra snapshot row. -/
namespace ViveProofs.Diagnostics.Clone
open Vive.Core KeyLower
open Vive.Source (Instruction)

private def bounded (i : Instr) (t : List Instruction × Option (Slot × String)) :=
  t.1.length = 1 ∧ t.2 = none ∨ t.1.length = 2 ∧ (keyOperand? i).isSome

private theorem one : bounded i ([x],none) := .inl ⟨rfl,rfl⟩
private theorem two (key : (keyOperand? i).isSome) : bounded i ([x,y],extra) := .inr ⟨rfl,key⟩

private theorem arity (run : reifyInstruction proc named keyName d bindings locals line ins next = .ok t) : bounded ins t := by
  suffices h : Result.Ensures (bounded ins) (reifyInstruction proc named keyName d bindings locals line ins next) by
    unfold Result.Ensures at h
    exact h _ run
  unfold reifyInstruction
  dsimp only
  repeat' first
    | intro _
    | exact one
    | exact two rfl
    | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
    | split

theorem width (ran : reifyInstruction proc named keyName d bindings locals line ins next = .ok (rows,extra)) :
    0 < (segment bindings line rows extra).length ∧ (segment bindings line rows extra).length ≤ 3 := by
  have n : rows.length = 1 ∨ rows.length = 2 := Or.imp And.left And.left (arity ran)
  cases extra <;> simp only [segment,List.length_append,List.length_map,Option.toList,List.length_cons,List.length_nil]
  all_goals omega

/-- A non-key instruction occupies one row in the reconstructed body. -/
theorem ordinary_width (plain : keyOperand? ins = none)
    (ran : reifyInstruction proc named keyName d bindings locals line ins next = .ok (rows,extra)) :
    (segment bindings line rows extra).length = 1 := by
  rcases arity ran with ⟨n,rfl⟩ | ⟨_,key⟩
  · simpa [segment] using n
  · simp [plain] at key

theorem fault : reifyInstruction p named keyName d bindings locals line .fault next = .ok ([.text ["fault"]],none) := rfl

theorem returned : reifyInstruction p named keyName d bindings locals line (.ret ok) next =
    .ok ([.text ["return",if ok then "ok" else "err"]],none) := rfl

theorem jump : reifyInstruction p named keyName d bindings locals line (.jump dst) next =
    .ok ([.text ["jump",blockName dst]],none) := rfl

end ViveProofs.Diagnostics.Clone
