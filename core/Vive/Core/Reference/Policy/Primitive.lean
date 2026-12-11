-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive.Eval
import Vive.Core.Reference.Policy.Question

/-! The complete effect of a primitive is fixed by its current
    operands, memory and at most one policy decision. -/
namespace Vive.Core.Reference.Policy
open Vive.Core Reference

private def capacity (slots : Slots) (op : Op) : Result Nat := do
  match op with
  | .destination (.prepare _ size) | .alloc _ size | .init _ size | .sinit _ size =>
    return (← readArg slots size).toNat
  | .fromWords _ words => return words.length
  | .cellNew .. => return 1
  | .reserve i n =>
    let value ← liveAt slots i
    let some (old,_) := value.growth | throw "expected storage"
    return (← readArg slots n).toNat - old
  | .shrinkTo i n =>
    let (old,live) ← readBuffer slots i
    let target := max live.size (← readArg slots n).toNat
    return if old ≤ target then 0 else target
  | _ => return 0

def need (slots : Slots) (m : Memory) : Op → Question
  | .joinStart => .admit
  | op => demand m ((capacity slots op).toOption.getD 0)

theorem primitive {slots : Slots} (ans : (need slots m op).answer p = (need slots m op).answer q) :
    runOp p slots m op = runOp q slots m op := by
  cases op <;> try rfl
  case joinStart =>
    change p.admitParallel = q.admitParallel at ans
    simp [runOp,ans]
  case destination op =>
    cases op <;> try rfl
    rename_i dst size
    cases h : readArg slots size <;>
      simp only [need,capacity,runOp,destinationOp,h,pure,Except.pure,bind,Except.bind,Except.toOption,Option.getD] at ans ⊢
    rw [agrees ans]
  case fromWords dst words =>
    change (demand m words.length).answer p = (demand m words.length).answer q at ans
    simp [runOp,newOwner,agrees ans]
  case cellNew =>
    change (demand m 1).answer p = (demand m 1).answer q at ans
    simp [runOp,agrees ans]
  case reserve dst size =>
    cases value : liveAt slots dst <;>
      simp only [need,capacity,runOp,value,pure,Except.pure,bind,Except.bind,Except.toOption,Option.getD] at ans ⊢
    rename_i store
    cases block : store.growth <;> simp only [block] at ans ⊢
    rename_i pair
    obtain ⟨old,grow⟩ := pair
    cases h : readArg slots size <;> simp only [h] at ans ⊢
    rw [agrees ans]
  case shrinkTo dst size =>
    cases value : readBuffer slots dst <;>
      simp only [need,capacity,runOp,value,pure,Except.pure,bind,Except.bind,Except.toOption,Option.getD] at ans ⊢
    rename_i pair
    obtain ⟨old,live⟩ := pair
    cases h : readArg slots size <;> simp only [h] at ans ⊢
    split at ans <;> simp_all only [if_true,if_false]
    rw [agrees ans]
  all_goals
    rename_i dst size
    cases h : readArg slots size <;>
      simp only [need,capacity,runOp,newOwner,h,pure,Except.pure,bind,Except.bind,Except.toOption,Option.getD] at ans ⊢
    rw [agrees ans]

end Vive.Core.Reference.Policy
