-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Bytes.Access

/-! A window may identify a single interval or carry a pitch,
    row count and row index. All five positions admit either
    named words or bounded literal values. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bytes
open Vive.Core
open Check (OperandScope)

def Series (s : OperandScope) (words : List String) (value : Option (WindowSeries Arg)) :=
  match words with
  | [] => value = none
  | [pitch,rows,index] => Args.three (fun p n i => some (WindowSeries.mk p n i))
    (SystemOp.Word s pitch) (SystemOp.Word s rows) (SystemOp.Word s index) value
  | _ => False

def Arguments (s : OperandScope) (dst src : Nat) (start count : String) (args : List String) (op : Op) :=
  ∃ series, Series s args series ∧
    Args.two (fun begin_ n => Operation.openWindow ⟨dst,src,begin_,n,series⟩)
      (SystemOp.Word s start) (SystemOp.Word s count) op

def Window (s : OperandScope) (dst src start count : String) (args : List String) (op : Op) :=
  ∃ i j, View s dst i ∧ View s src j ∧ Permission s i j ∧ Arguments s i j start count args op

theorem arguments_iff (s : OperandScope) (dst src : Nat) (start count : String) (args : List String) :
    (do
      let series ← match args with
        | [] => pure none
        | [pitch,rows,index] => pure (some (WindowSeries.mk (← s.word pitch) (← s.word rows) (← s.word index)))
        | _ => throw "expected bytes.window child parent first width [pitch rows index]"
      return (Operation.openWindow ⟨dst,src,(← s.word start),(← s.word count),series⟩ : Op)) = .ok op ↔
      Arguments s dst src start count args op := by
  rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,_⟩⟩⟩⟩ <;>
    simp [Arguments,Series,Args.two,Args.three,Header.bind_iff,SystemOp.word_iff,throw,pure,Except.pure,
      exists_and_right,exists_and_left]
  constructor
  · rintro ⟨p,a,n,b,i,c,rest⟩; exact ⟨_,⟨p,a,n,b,i,c,rfl⟩,rest⟩
  · rintro ⟨_,⟨p,a,n,b,i,c,rfl⟩,rest⟩; exact ⟨p,a,n,b,i,c,rest⟩

end ViveProofs.CoreSyntax.StorageOp.Bytes
