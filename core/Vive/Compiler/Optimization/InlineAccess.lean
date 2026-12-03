-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Transport
import Vive.Core.Optimize.ExactAccess

/-! One execution of a checked access, expressed either in caller
positions selected by ExactAccess.apply or in the corresponding formal
positions. The relation includes both transport on refusal and the
update to the complete parent frame or backing memory on success. -/

namespace Vive.Compiler.Optimization.InlineAccess
open Core Reference Transport

def operation (a : ExactAccess) : Op :=
  match a.layout, a.payload with
  | none,.read d => .load d a.view a.index
  | some fmt,.read d => .byteLoad d a.view a.index fmt
  | none,.write v => .store a.view a.index v
  | some fmt,.write v => .byteStore a.view a.index v fmt

def describe (op : Op) : Option {a : ExactAccess // operation a = op} :=
  match op with
  | .load d i k => some ⟨⟨i,k,none,.read d⟩,rfl⟩
  | .byteLoad d i k fmt => some ⟨⟨i,k,some fmt,.read d⟩,rfl⟩
  | .store i k v => some ⟨⟨i,k,none,.write v⟩,rfl⟩
  | .byteStore i k v fmt => some ⟨⟨i,k,some fmt,.write v⟩,rfl⟩
  | _ => none

def publishable (a : ExactAccess) (params : List Nat) (size : Nat) : Bool :=
  match a.layout, a.payload with
  | _,.read d => writable params size d
  | none,.write _ => writable params size a.view
  | some _,.write _ => true

private def Runs (args : List Nat) (s t : Slots) (policy : RunPolicy) (m : Memory) (op : Op) (out : Effect) :=
  ∃ post, runOp policy t m op = .ok post ∧ Returns args s out post

variable {args : List Nat} {s t : Slots} {policy : RunPolicy} {m : Memory} {out : Effect} {i j : Nat} {x y : Arg}
  (mirror : Mirrors args s t) (view : args[j]? = some i) (index : mapArg args x = some y)
include mirror view index

private theorem readWord (pos : args[d]? = some r) (ok : writable args s.size d)
    (raw : runOp policy s m (.load r i y) = .ok out) : Runs args s t policy m (.load d j x) out := by
  obtain ⟨cells,got,next⟩ := Result.bind_ok raw
  obtain ⟨k,num,last⟩ := Result.bind_ok next
  dsimp only at last
  cases hit : cells[k.toNat]? <;> simp only [hit] at last <;> cases last
  · refine ⟨_,?_,mirror.unchanged⟩
    simp only [runOp,mirror.words view got,mirror.word index num,hit,bind,Except.bind,pure,Except.pure]
  · refine ⟨_,?_,mirror.published pos ok⟩
    simp only [runOp,mirror.words view got,mirror.word index num,hit,bind,Except.bind,pure,Except.pure]

private theorem readBytes (pos : args[d]? = some r) (ok : writable args s.size d)
    (raw : runOp policy s m (.byteLoad r i y fmt) = .ok out) : Runs args s t policy m (.byteLoad d j x fmt) out := by
  obtain ⟨bytes,got,next⟩ := Result.bind_ok raw
  obtain ⟨k,num,last⟩ := Result.bind_ok next
  dsimp only at last
  split at last <;> cases last
  · rename_i check
    refine ⟨_,?_,mirror.unchanged⟩
    simp only [runOp,mirror.bytes view got,mirror.word index num,bind,Except.bind,pure,Except.pure,if_pos check]
  · rename_i check
    refine ⟨_,?_,mirror.published pos ok⟩
    simp only [runOp,mirror.bytes view got,mirror.word index num,bind,Except.bind,pure,Except.pure,if_neg check]

private theorem writeWord (place : mapArg args a = some b) (ok : writable args s.size j)
    (raw : runOp policy s m (.store i y b) = .ok out) : Runs args s t policy m (.store j x a) out := by
  obtain ⟨v,got,next⟩ := Result.bind_ok raw
  cases v <;> try contradiction
  obtain ⟨k,num,cont⟩ := Result.bind_ok next
  obtain ⟨w,val,last⟩ := Result.bind_ok cont
  dsimp only at last
  split at last <;> cases last
  · rename_i check
    refine ⟨_,?_,mirror.unchanged⟩
    simp only [runOp,mirror.live view got,mirror.word index num,mirror.word place val,bind,Except.bind,pure,Except.pure,if_pos check]
  · rename_i check
    refine ⟨_,?_,mirror.published view ok⟩
    simp only [runOp,mirror.live view got,mirror.word index num,mirror.word place val,bind,Except.bind,pure,Except.pure,if_neg check]

private theorem writeBytes (place : mapArg args a = some b)
    (raw : runOp policy s m (.byteStore i y b fmt) = .ok out) : Runs args s t policy m (.byteStore j x a fmt) out := by
  obtain ⟨bytes,got,next⟩ := Result.bind_ok raw
  obtain ⟨k,num,cont⟩ := Result.bind_ok next
  obtain ⟨w,val,last⟩ := Result.bind_ok cont
  dsimp only at last
  split at last
  · rename_i check
    cases last
    refine ⟨_,?_,mirror.unchanged⟩
    simp only [runOp,mirror.bytes view got,mirror.word index num,mirror.word place val,bind,Except.bind,pure,Except.pure,if_pos check]
  · rename_i check
    obtain ⟨_,_,loop⟩ := Result.bind_ok last
    obtain ⟨data,written,done⟩ := Result.bind_ok loop
    cases done
    simp only [bind,Except.bind,pure,Except.pure] at written
    refine ⟨_,?_,mirror.unchanged⟩
    simp only [runOp,mirror.bytes view got,mirror.word index num,mirror.word place val,bind,Except.bind,pure,Except.pure,if_neg check]
    rw [written]

omit view index

theorem apply {a : ExactAccess} (mapped : a.apply args = some outer) (output : publishable a args s.size)
    (raw : runOp policy s m outer = .ok out) :
    ∃ post, runOp policy t m (operation a) = .ok post ∧ Returns args s out post := by
  obtain ⟨view,index,fmt,payload⟩ := a
  obtain ⟨i,got,next⟩ := Option.bind_eq_some.mp mapped
  obtain ⟨y,idx,last⟩ := Option.bind_eq_some.mp next
  cases payload <;> obtain ⟨z,value,hit⟩ := Option.bind_eq_some.mp last
  all_goals cases fmt <;> cases hit
  · exact readWord mirror got idx value output raw
  · exact readBytes mirror got idx value output raw
  · exact writeWord mirror got idx value output raw
  · exact writeBytes mirror got idx value raw

end Vive.Compiler.Optimization.InlineAccess
