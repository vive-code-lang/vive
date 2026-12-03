-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.History

/-!
# The effect of an indexed exchange

The lexical action carries the aggregate and the incoming element.
A hit returns the aggregate with that element installed and the
previous element. A miss returns the original pair. An exchange
leaves the allocation and release history intact.
-/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

namespace Exchange
variable {policy : RunPolicy}

def miss (i : UInt64) (a b : Option Value) : Exchange := ⟨.item i,#[a,b],false,#[a,b]⟩

def hit (i : UInt64) (a b : Option Value) (next prior : Value) : Exchange :=
  ⟨.item i,#[a,b],true,#[some next,some prior]⟩

def replace (i : UInt64) (a b : Option Value) : Option Exchange :=
  match a with
  | some (.buffer cap cells) | some (.reference (.buffer cap cells)) => do
    let incoming ← b
    match IndexedBuffer.exchange cells i.toNat incoming with
    | none => return miss i a b
    | some (new,old) => return hit i a b (.buffer cap new) old
  | some (.record fields) =>
    match fields[i.toNat]? with
    | none => some (miss i a b)
    | some old => b.map fun incoming => hit i a b (.record (fields.set i.toNat incoming)) old
  | _ => none

private theorem slot (s : Slots) (i : Nat) : (liveAt s i).toOption = s[i]! := by
  unfold liveAt
  cases get : s[i]? with
  | none => simp [get,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,throw,Except.toOption]; rfl
  | some v => cases v <;> simp [get,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,throw,Except.toOption,pure,Except.pure]

private theorem within {s : Slots} {i : Nat} (value : liveAt s i = .ok v) : i < s.size := by
  have same := slot s i
  rw [value] at same
  by_cases absent : i < s.size
  · exact absent
  rw [getElem!_neg s i absent] at same
  contradiction

private theorem pair {s : Slots} {x y : Nat} (one : x < s.size) (two : y < s.size) (diff : x ≠ y) :
    let out : Effect := ⟨true,(s.setIfInBounds x (some a)).setIfInBounds y (some b),m⟩
    item i x y s out = hit i s[x]! s[y]! a b := by
  simp [item,hit,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.set!_eq_setIfInBounds,one,two,diff,Ne.symm diff]

private def finalPair (i : UInt64) (x y : Nat) (s : Slots) (out : Effect) := (item i x y s out,out.mem)

private theorem responds {s : Slots} {x y : Nat} (diff : x ≠ y) :
    (runOp policy s m (.exchange x (.lit i) y)).toOption.map (finalPair i x y s) =
      (replace i s[x]! s[y]!).map (·,m) := by
  have left := (slot s x).symm
  have right := (slot s y).symm
  cases a : liveAt s x <;> simp only [a,Except.toOption] at left
  · simp [Except.toOption,runOp,a,left,replace,bind,Except.bind]
  rename_i v
  cases v
  case record fields =>
    cases cell : fields[i.toNat]? with
    | none => simp [Except.toOption,runOp,readArg,a,left,replace,cell,bind,Except.bind,pure,Except.pure,finalPair,item,miss]
    | some old =>
      cases b : liveAt s y <;> simp only [b,Except.toOption] at right
      · simp [Except.toOption,runOp,readArg,a,b,left,right,replace,cell,bind,Except.bind,pure,Except.pure]
      · simp [Except.toOption,runOp,readArg,a,b,left,right,replace,cell,bind,Except.bind,pure,Except.pure,finalPair,pair (within a) (within b) diff]

  case' reference src => cases src
  all_goals try solve | simp [pure,Except.pure,runOp,readBuffer,replace,a,left,bind,Except.bind,throw,Except.toOption]
  all_goals
    rename_i cap cells
    cases b : liveAt s y <;> simp only [b,Except.toOption] at right
    · simp [Except.toOption,runOp,readBuffer,readArg,replace,a,b,left,right,bind,Except.bind,pure,Except.pure]
    rename_i val
    cases r : IndexedBuffer.exchange cells i.toNat val with
    | none => simp [Except.toOption,runOp,readBuffer,readArg,replace,a,b,left,right,bind,Except.bind,pure,Except.pure,r,finalPair,item,miss]
    | some p =>
      cases p
      simp [Except.toOption,runOp,readBuffer,readArg,replace,a,b,left,right,bind,Except.bind,pure,Except.pure,r,finalPair,pair (within a) (within b) diff]

theorem replace_of_run {s : Slots} {x y : Nat} (diff : x ≠ y) (ran : runOp policy s m (.exchange x (.lit i) y) = .ok out) :
    replace i s[x]! s[y]! = some (item i x y s out) ∧ out.mem = m := by
  have same := (responds (s := s) (m := m) (policy := policy) (i := i) diff).symm
  rw [ran] at same
  obtain ⟨r,found,values⟩ := Option.map_eq_some'.mp same
  obtain ⟨rfl,mem⟩ := Prod.mk.inj values
  exact ⟨found,mem.symm⟩

theorem run_of_replace {s : Slots} {x y : Nat} (diff : x ≠ y) (result : replace i s[x]! s[y]! = some reply) :
    ∃ out, runOp policy s m (.exchange x (.lit i) y) = .ok out ∧ item i x y s out = reply ∧ out.mem = m := by
  have same := responds (s := s) (m := m) (policy := policy) (i := i) diff
  rw [result] at same
  obtain ⟨out,found,values⟩ := Option.map_eq_some'.mp same
  refine ⟨out,?_,Prod.mk.inj values⟩
  cases read : runOp policy s m (.exchange x (.lit i) y) <;> simp [read,Except.toOption] at found
  cases found
  rfl

end Exchange

end Vive.Compiler.Correspondence.Marked
