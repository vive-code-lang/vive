-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.Effects
import Vive.Compiler.Correspondence.Sound

namespace Vive.Compiler.Correspondence.Iteration
open Core Reference Frame.Order

/-- The operand observed by the body at one binding. Byte contents can
    have changed since the previous iteration. A span keeps its offset
    within the original word array. -/
inductive Input where
  | index
  | bytes (view : ByteView) (data : ByteArray)
  | table (values : Array UInt64)
  | words (values : Subarray UInt64)

def Input.at : Input → Nat → Option UInt64
  | .index,i => some i.toUInt64
  | .bytes v data,i => if i < v.length then some data[v.start+i]!.toUInt64 else none
  | .table values,i => values[i]?
  | .words values,i => values[i]?

def Item.input (item : Item) (s : Slots) (m : Memory) : Result Input := do
  match item with
  | .index _ => return .index
  | .byte _ src =>
    let v ← readByteView s src
    return .bytes v m.regions[v.region]!
  | .word _ src => return .words (← readWords s src)

def Item.publish (item : Item) (s : Slots) (m : Memory) : Option UInt64 → Reference.Effect
  | none => ⟨false,s,m⟩
  | some w => ⟨true,s.set! item.dst (some (.word w)),m⟩

/-- The real Reference instruction reads the current index, returns
    the corresponding item and changes only the binder slot. Missing
    items refuse with the original slots and memory. -/
theorem Item.effect (item : Item) (read : readArg s (.reg counter) = .ok i) :
    runOp policy s m (item.op counter) =
      (item.input s m).map (fun src => item.publish s m (src.at i.toNat)) := by
  cases item with
  | index d => simp [op,runOp,read,input,Input.at,publish,dst,bind,Except.bind,pure,Except.pure,Except.map]
  | byte d b =>
    cases h : readByteView s b with
    | error why => simp [op,runOp,input,h,bind,Except.bind,Except.map]
    | ok v =>
      simp only [op,runOp,input,h,read,Input.at,ByteLayout.bytes,bind,Except.bind,pure,Except.pure,Except.map]
      by_cases inside : i.toNat < v.length
      · simp [inside,(show ¬ i.toNat+1 > v.length by omega),publish,dst,octet]
      · simp [inside,(show i.toNat+1 > v.length by omega),publish]
  | word d b =>
    cases h : readWords s b with
    | error why => simp [op,runOp,input,h,bind,Except.bind,Except.map]
    | ok xs =>
      simp only [op,runOp,input,h,read,Input.at,bind,Except.bind,pure,Except.pure,Except.map]
      cases xs[i.toNat]? <;> rfl

private theorem actual (item : Item) (ran : Performs g dec policy s (item.op k) sample ok t) :
    ∃ m out, sample = .primitive m out ∧ out.ok = ok ∧ out.slots = t ∧ runOp policy s m (item.op k) = .ok out := by
  cases item <;> cases ran
  all_goals first | contradiction | exact ⟨_,_,rfl,rfl,rfl,by assumption⟩

theorem Item.delivered (item : Item) (ran : Performs g dec policy s (item.op k) sample true t)
    (held : readArg s (.reg k) = .ok i) (fits : item.dst < s.size) :
    ∃ m src w, item.input s m = .ok src ∧ src.at i.toNat = some w ∧
      sample = .primitive m ⟨true,t,m⟩ ∧ t = s.set! item.dst (some (.word w)) ∧
      readArg t (.reg item.dst) = .ok w := by
  obtain ⟨m,out,rfl,ok,rfl,run⟩ := actual item ran
  rw [Item.effect item held] at run
  cases input : item.input s m with
  | error e => simp [input,Except.map] at run
  | ok src =>
    simp only [input,Except.map,Except.ok.injEq] at run
    cases at_ : src.at i.toNat with
    | none => simp [←run,at_,Item.publish] at ok
    | some value =>
      rw [at_] at run
      cases run
      exact ⟨m,src,value,input,at_,rfl,rfl,read_index fits value⟩

theorem Item.refused (item : Item) (ran : Performs g dec policy s (item.op k) sample false t)
    (held : readArg s (.reg k) = .ok i) :
    ∃ m src, item.input s m = .ok src ∧ src.at i.toNat = none ∧
      sample = .primitive m ⟨false,s,m⟩ ∧ t = s := by
  obtain ⟨m,out,rfl,ok,rfl,run⟩ := actual item ran
  rw [Item.effect item held] at run
  cases input : item.input s m with
  | error e => simp [input,Except.map] at run
  | ok src =>
    simp only [input,Except.map,Except.ok.injEq] at run
    cases at_ : src.at i.toNat with
    | none =>
      rw [at_] at run
      cases run
      exact ⟨m,src,input,at_,rfl,rfl⟩
    | some value => simp [←run,at_,Item.publish] at ok

end Vive.Compiler.Correspondence.Iteration
