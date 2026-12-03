-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Linear
import Vive.C.Scalar.Motion.Facts

/-! A visible base increment changes the offset in the equation
    for its cached value. Reconstruct the candidate from the
    exact expression and check the emitting C word assignment. -/
namespace Vive.C.Scalar.Motion

def bumped (base : Place) (delta : UInt64) (next : String) :=
  Block.transfer ⟨[],[bump base delta],next⟩

inductive Rebase (a : Address) : Memo → Block → Memo → Prop where
  | inc (f : Linear) (delta : UInt64) (next : String) (distinct : a f.base ≠ a f.key) :
      Rebase a f.memo (bumped f.base delta next) (f.rebase delta).memo

private def increment? : Block → Option (UInt64 × String)
  | .transfer ⟨[],[act],next⟩ => do return (← amount? act,next)
  | _ => none

def Rebase.read? (a : Address) (b : Block) (m : Memo) : Option {next // Rebase a m b next} := do
  let f ← Linear.read? m
  let (d,next) ← increment? b
  if h : f.memo = m ∧ bumped f.base d next = b ∧ a f.base ≠ a f.key then
    have r := Rebase.inc f d next h.2.2
    return ⟨(f.rebase d).memo,by rwa [h.1,h.2.1] at r⟩
  none

def rebase? (a : Address) (b : Block) (m : Memo) := (Rebase.read? a b m).map Subtype.val
abbrev Renews (a : Address) (b : Block) (n : Need) (m : Memo) := m ∈ n.saved.filterMap (rebase? a b)

theorem renews (h : Renews a b n m) : ∃ old ∈ n.saved, Rebase a old b m := by
  obtain ⟨old,hit,x⟩ := List.mem_filterMap.mp h
  obtain ⟨new_,_,rfl⟩ := Option.map_eq_some'.mp x
  exact ⟨old,hit,new_.property⟩

end Vive.C.Scalar.Motion
