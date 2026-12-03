-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Reader
import Vive.Core.Reference.CallInventory

/-! The actual destination fill in a lane. The reservation ticket is
    the position in the result arena, and the payload is the value
    published there before restarting the lane. -/
namespace Vive.Core.Reference.Library.TaskGroup.Lane

open Provider (Execution)

def identity : Option Value → Option Nat
  | some (.opaque _ n) | some (.reference (.opaque _ n)) => some n
  | _ => none

def selects (view index item : Option Value) (pool : Nat) (i : UInt64) (v : Value) :=
  identity view = some pool ∧ index = word i ∧ item = some v

def settle (m : Memory) (pool : Nat) (i : UInt64) (value : Value) :=
  {m with arenas := m.arenas.insert pool (Destination.settle m.arenas[pool]! i.toNat (some value))}

private theorem live (slots : Slots) : liveAt slots i = .ok v ↔ slots[i]! = some v := by
  rw [CallInventory.value_eq_join]
  unfold liveAt
  cases slots[i]?.join <;> simp [throw]

private theorem index (slots : Slots) : readArg slots (.reg i) = .ok n ↔ slots[i]! = word n := by
  change _ ↔ slots[i]! = some (.word n)
  rw [←live]
  unfold readArg
  cases h : liveAt slots i with
  | error _ => simp [h,bind,Except.bind]
  | ok v => cases v <;> simp [h,bind,Except.bind,pure,Except.pure,throw]

private theorem arena (slots : Slots) : Reference.arena slots i = .ok id_ ↔ identity slots[i]! = some id_ := by
  unfold Reference.arena liveAt
  rw [CallInventory.value_eq_join]
  cases slots[i]?.join with
  | none => simp [bind,Except.bind,throw,identity]
  | some v =>
    cases v with
    | reference w => cases w <;> simp [bind,Except.bind,throw,identity,pure,Except.pure]
    | _ => simp [bind,Except.bind,throw,identity,pure,Except.pure]

theorem fill_effect {slots : Slots} :
    runOp policy slots m (.destination (.fill view ticket item)) = .ok out ↔
      ∃ id_ i value, selects slots[view]! slots[ticket]! slots[item]! id_ i value ∧
        out = ⟨true,(slots.set! ticket none).set! item none,settle m id_ i value⟩ := by
  constructor
  · intro raw
    obtain ⟨id_,v,raw⟩ := Result.bind_ok raw
    obtain ⟨i,pos,raw⟩ := Result.bind_ok raw
    obtain ⟨x,got,raw⟩ := Result.bind_ok raw
    exact ⟨id_,i,x,⟨(arena slots).mp v,(index slots).mp pos,(live slots).mp got⟩,(Except.ok.inj raw).symm⟩
  · rintro ⟨id_,i,x,⟨u,v,w⟩,rfl⟩
    simp [runOp,destinationOp,(arena slots).mpr u,(index slots).mpr v,(live slots).mpr w,
      bind,Except.bind,pure,Except.pure,settle]

theorem fill {f : Machine.Frame} (site : f.proc.code[f.pc]? = some (.step (.destination (.fill v i x)) y z)) :
    Execution p policy oracle f [] m h stop mem k ↔
      ∃ pool ticket val, selects f.slots[v]! f.slots[i]! f.slots[x]! pool ticket val ∧
        Execution p policy oracle ⟨f.proc,y,(f.slots.set! i none).set! x none⟩ [] (settle m pool ticket val) h stop mem k := by
  constructor
  · intro path
    obtain ⟨_,_,step,suffix⟩ := Execution.first.mp path
    cases step with
    | foreign call => cases call with | dispatch s _ _ _ _ => rw [site] at s; cases s
    | ordinary run =>
      simp [Machine.advance,site] at run
      obtain ⟨out,raw,eq⟩ := Result.bind_ok run
      obtain ⟨pool,pos,val,reads,rfl⟩ := fill_effect.mp raw
      cases eq
      exact ⟨pool,pos,val,reads,suffix⟩
  · rintro ⟨pool,pos,val,reads,rest⟩
    have run := (fill_effect (policy := policy) (m := m)).mpr ⟨pool,pos,val,reads,rfl⟩
    exact .next (.ordinary (Library.advance_step site run)) rest

theorem reads {slots : Slots} (sel : selects slots[v]! slots[i]! slots[j]! pool n val) :
    Reference.arena slots v = .ok pool ∧ readArg slots (.reg i) = .ok n ∧ liveAt slots j = .ok val :=
  ⟨(arena slots).mpr sel.1,(index slots).mpr sel.2.1,(live slots).mpr sel.2.2⟩

end Vive.Core.Reference.Library.TaskGroup.Lane
