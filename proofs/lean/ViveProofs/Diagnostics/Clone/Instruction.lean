-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Clone.Stream

/-! Exact control operations and source-row counts in the generic
    reifier. A key update can insert one extra snapshot row. -/
namespace ViveProofs.Diagnostics.Clone
open Vive.Core KeyLower
open Vive.Source (Instruction)

private def bounded (t : List Instruction × Option (Slot × String)) := t.1.length = 1 ∨ t.1.length = 2

private theorem one : bounded ([x],extra) := .inl rfl
private theorem two : bounded ([x,y],extra) := .inr rfl

private theorem arity (proc named keyName d bindings locals line ins next) :
    Result.Ensures bounded (reifyInstruction proc named keyName d bindings locals line ins next) := by
  unfold reifyInstruction
  dsimp only
  repeat' first
    | intro _
    | exact one
    | exact two
    | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
    | split

theorem width (ran : reifyInstruction proc named keyName d bindings locals line ins next = .ok (rows,extra)) :
    0 < (segment bindings line rows extra).length ∧ (segment bindings line rows extra).length ≤ 3 := by
  have b := arity proc named keyName d bindings locals line ins next
  unfold Result.Ensures at b
  have n := b _ ran
  change rows.length = 1 ∨ rows.length = 2 at n
  cases extra <;> simp only [segment,List.length_append,List.length_map,Option.toList,List.length_cons,List.length_nil]
  all_goals omega

theorem fault : reifyInstruction p named keyName d bindings locals line .fault next = .ok ([.text ["fault"]],none) := rfl

theorem returned : reifyInstruction p named keyName d bindings locals line (.ret ok) next =
    .ok ([.text ["return",if ok then "ok" else "err"]],none) := rfl

theorem jump : reifyInstruction p named keyName d bindings locals line (.jump dst) next =
    .ok ([.text ["jump",blockName dst]],none) := rfl

end ViveProofs.Diagnostics.Clone
