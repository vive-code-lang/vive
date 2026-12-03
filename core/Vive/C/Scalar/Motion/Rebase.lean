-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Translation

/-! A visible base increment changes the offset in the equation
    for its cached value. Reconstruct the candidate from the
    exact expression and check the emitting C word assignment. -/
namespace Vive.C.Scalar.Motion

inductive Rebase (a : Address) (n : Need) : Memo → Block → Memo → Prop where
  | inc (f : Linear) (delta : UInt64) (shift : Translation n f.base b delta) (distinct : a f.base ≠ a f.key) :
      Rebase a n f.memo b (f.rebase delta).memo

def Rebase.read? (a : Address) (n : Need) (b : Block) (m : Memo) : Option {next // Rebase a n m b next} := do
  let f ← Linear.read? m
  let d ← Translation.read n f.base b
  if h : f.memo = m ∧ a f.base ≠ a f.key then
    return ⟨(f.rebase d.val).memo,h.1 ▸ Rebase.inc f d.val d.property h.2⟩
  none

def rebase? (a : Address) (n : Need) (b : Block) (m : Memo) := (Rebase.read? a n b m).map Subtype.val
abbrev Renews (a : Address) (b : Block) (n : Need) (m : Memo) := m ∈ n.saved.filterMap (rebase? a n b)

theorem renews (h : Renews a b n m) : ∃ old ∈ n.saved, Rebase a n old b m := by
  obtain ⟨old,hit,x⟩ := List.mem_filterMap.mp h
  obtain ⟨new_,_,rfl⟩ := Option.map_eq_some'.mp x
  exact ⟨old,hit,new_.property⟩

end Vive.C.Scalar.Motion
