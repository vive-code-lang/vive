-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Arguments
import Vive.Core.Check.OperandTypes
import ViveProofs.CoreSyntax.SystemOp.Scope
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Window

/-! Exact successful outcomes of the typed call-argument reader.
    A whole place resolves directly. A window projection retains the
    same owner index, its argument position and both checked bounds. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc CallWindow Result)
open Vive.Core.Check (OperandScope slotIndex slotAt indexedSlot wordArg typedSlot typedSlot_iff)
open Vive.Core.Result (bind_ok)

namespace Window

private theorem slot (d : Proc) (i : Nat) :
    (OperandScope.ofProc d).slot i = slotAt d i := indexedSlot d i

private theorem typed :
    (OperandScope.ofProc d).typed w ty = .ok i ↔ typedSlot d w ty = .ok i := by
  rw [SystemOp.typed_iff,SystemOp.Typed,SystemOp.Place,OperandScope.index_iff,slot,typedSlot_iff]

private theorem word_iff :
    (OperandScope.ofProc d).word w = .ok a ↔ wordArg d w = .ok a := by
  simp only [OperandScope.word,wordArg,Header.bind_iff]
  cases e : Vive.Core.wordLiteral? w with
  | error msg => simp
  | ok x => cases x <;> simp only [Except.ok.injEq,exists_eq_left',pure_bind,Header.bind_iff,typed]

def Suitable (d : Proc) (i : Nat) :=
  let ty := (slotAt d i).ty
  ty.isWindow || ty.sliceElement?.isSome

def Resolved (d : Proc) (w : Window) (position index : Nat) (view : CallWindow) :=
  slotIndex d w.owner = .ok index ∧ Suitable d index ∧ view.position = position ∧
    wordArg d w.start = .ok view.start ∧ wordArg d w.count = .ok view.count

private def admit (d : Proc) (pos : Nat) (w : Window) : Result (Nat × Option CallWindow) := do
  let i ← (OperandScope.ofProc d).index w.owner
  unless Suitable d i do throw s!"'{w.owner}' cannot supply a window"
  return (i,some {position:=pos,start:=←(OperandScope.ofProc d).word w.start,count:=←(OperandScope.ofProc d).word w.count})

private theorem admit_iff : admit d pos w = .ok (i,view) ↔ ∃ v, view = some v ∧ Resolved d w pos i v := by
  constructor
  · intro ok
    unfold admit at ok
    obtain ⟨j,own,rest⟩ := bind_ok ok
    by_cases ty : Suitable d j
    · simp only [ty,↓reduceIte,pure_bind] at rest
      obtain ⟨a,ha,rest⟩ := bind_ok rest
      obtain ⟨b,hb,rest⟩ := bind_ok rest
      cases rest
      exact ⟨_,rfl,(OperandScope.index_iff ..).mp own,ty,rfl,word_iff.mp ha,word_iff.mp hb⟩
    · simp [ty] at rest; cases rest
  · rintro ⟨⟨p,a,b⟩,rfl,owner,ty,rfl,start,count⟩
    simp [admit,(OperandScope.index_iff ..).mpr owner,ty,word_iff.mpr start,word_iff.mpr count,bind,Except.bind,pure,Except.pure]

private theorem factor (d : Proc) (word : String) (pos : Nat) :
    (OperandScope.ofProc d).callActual word pos = if !word.contains '[' then (do return (←(OperandScope.ofProc d).index word,none))
    else match parse word with
      | none => .error s!"expected view[offset,count], got '{word}'"
      | some w => admit d pos w := by
  by_cases open_ : word.contains '['
  · simp only [OperandScope.callActual,open_,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind,parse]
    split
    · rename_i base range eq
      rw [eq]
      by_cases close : range.endsWith "]"
      · simp only [close,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind]
        generalize (range.dropRight 1).splitOn "," = words
        rcases words with _|⟨a,_|⟨b,_|⟨c,rest⟩⟩⟩ <;> simp [admit,Suitable,pure_bind,slot] <;> rfl
      · simp [close]; rfl
    · split <;> simp_all; rfl
  · simp [OperandScope.callActual,open_]

theorem Spelled.bracket (h : Spelled token w) : token.contains '[' := by
  rw [Text.contains_iff,h.1]
  simp [pack,parts]

theorem actual_iff :
    (OperandScope.ofProc d).callActual word pos = .ok (i,some view) ↔ ∃ w, Spelled word w ∧ Resolved d w pos i view := by
  rw [factor]
  constructor
  · intro ok
    split at ok
    · obtain ⟨_,_,rest⟩ := bind_ok ok; cases rest
    · split at ok
      · contradiction
      · rename_i w parsed
        obtain ⟨_,eq,res⟩ := admit_iff.mp ok
        cases Option.some.inj eq
        exact ⟨w,parse_iff.mp parsed,res⟩
  · rintro ⟨w,sp,status⟩
    simp [sp.bracket,parse_iff.mpr sp,admit_iff,status]

theorem whole_iff :
    (OperandScope.ofProc d).callActual word pos = .ok (i,none) ↔ '[' ∉ word.toList ∧ slotIndex d word = .ok i := by
  rw [factor,←Text.contains_iff]
  by_cases bracket : word.contains '['
  · cases e : parse word <;> simp [bracket,admit_iff]
  · rw [← OperandScope.index_iff]
    cases e : (OperandScope.ofProc d).index word <;> simp [bracket,bind,Except.bind,pure,Except.pure]

end Window

end ViveProofs.CoreSyntax.Ebnf.StorageCall
