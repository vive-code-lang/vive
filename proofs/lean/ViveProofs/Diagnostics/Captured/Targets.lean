-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Targets
import ViveProofs.CoreSyntax.Body.Label
import ViveProofs.CoreSyntax.Call.Supplied

/-! Renaming a target retains the label, opcode, complete fault row and direct call arguments. -/
namespace ViveProofs.Diagnostics.Captured
open Vive.Core

open Vive.Source (statement Instruction)
open Vive.Source.Targets
open CoreSyntax.Call (Direct)

private def pack (label : Option String) (body : List String) := (label.map (· ++ ":")).toList ++ body

private theorem assembled (src : CoreSyntax.Body.Statement words label body) (head : after_.head? = body.head?) :
    statement (pack label after_) = (label,after_) := by
  apply CoreSyntax.Body.statement_iff.mpr
  cases src with
  | marked mark => exact .marked rfl
  | empty => cases after_ <;> first | contradiction | exact .empty
  | unmarked plain =>
    cases after_ with
    | nil => contradiction
    | cons w ws => cases Option.some.inj head; exact .unmarked plain

private theorem noTarget (words : List String) (head : words.head? = some "fault") : indices words = [] := by
  cases words <;> try contradiction
  cases Option.some.inj head
  rfl

def command (words : List String) := (statement words).2
def opcode (words : List String) := (command words).head?

inductive Retargeted : List String → List String → Prop where
  | same : Retargeted ws ws
  | call : Retargeted (op :: src :: args) (op :: dst :: args)

theorem Retargeted.initial (r : Retargeted words (op :: dst :: args)) : ∃ t, words = op :: t :: args := by
  cases r <;> exact ⟨_,rfl⟩

theorem Retargeted.symm (h : Retargeted a b) : Retargeted b a := by
  cases h with | same => exact .same | call => exact .call

theorem Retargeted.trans (r : Retargeted a b) (s : Retargeted b c) : Retargeted a c := by
  cases r with
  | same => exact s
  | call => cases s <;> exact .call

theorem indexing (mode : Direct op) (head_ : (words : List String).head? = some op) : indices words = [1] := by
  have off {w : String} (e : some w = some op) (n : w ∉ ["call","tail","call.isolated"])
      (bad : w.toList.take 12 ≠ "call.permit[".toList) : False :=
    mode.different w n bad (Option.some.inj e).symm
  unfold indices
  split
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 => exact (off head_ (by decide) (by decide)).elim
  case h_7 =>
    cases Option.some.inj head_
    simp [CoreSyntax.Call.direct_iff,mode]
  case h_8 => cases head_

/-- Rewriting application targets preserves the label and opcode.
    Lines with a fault opcode are carried verbatim. -/
structure Same (old revised : List String) : Prop where
  mark : (statement revised).1 = (statement old).1
  op : opcode revised = opcode old
  fault : opcode old = some "fault" → revised = old
  direct : ∀ {k}, Direct k → opcode old = some k → Retargeted (command old) (command revised)

theorem Same.refl (ws : List String) : Same ws ws := ⟨rfl,rfl,fun _ => rfl,fun _ _ => .same⟩

theorem Same.trans (a : Same ws mid) (b : Same mid dst) : Same ws dst :=
  ⟨b.mark.trans a.mark,b.op.trans a.op,fun h => (b.fault (a.op.trans h)).trans (a.fault h),
    fun d h => (a.direct d h).trans (b.direct d (a.op.trans h))⟩

theorem Same.initial_call (h : Same ws us) (d : Direct k) (form : command us = k :: dst :: args) :
    ∃ src, command ws = k :: src :: args := by
  have first : opcode ws = some k := by rw [←h.op,opcode,form]; rfl
  have result := h.direct d first
  rw [form] at result
  exact result.initial

theorem Same.target_call (h : Same ws us) (d : Direct k) (form : command ws = k :: src :: args) :
    ∃ dst, command us = k :: dst :: args := by
  have result := h.direct d (by rw [opcode,form]; rfl)
  rw [form] at result
  exact result.symm.initial

theorem application (words : List String) (f : String → Id String) :
    Same words (mapApplications words f).run := by
  unfold mapApplications
  cases src : statement words with
  | mk label body =>
    dsimp only
    split
    · exact .refl _
    rename_i targets
    cases body with
    | nil => exact .refl _
    | cons op args =>
      let out := (mapApplications.operands f 1 (indices (op :: args)) [] args).run
      change Same words (pack label (op :: out))
      have parsed := assembled (CoreSyntax.Body.statement_iff.mp src) (after_ := op :: out) rfl
      refine ⟨by rw [parsed,src],by simp [opcode,command,parsed,src],?_,?_⟩
      · intro bad
        simp only [opcode,command,src] at bad
        simp [noTarget _ bad] at targets
      · intro k d found
        simp only [opcode,command,src] at found
        simp only [command,src,parsed]
        simp only [out,indexing d found]
        cases args with
        | nil => exact .same
        | cons x xs => cases xs <;> exact .call

theorem instruction (ins : Instruction) (f : String → Id String) :
    Same ins.words ((mapInstruction ins f).run.words) := by
  cases ins with
  | text ws => exact application ws _
  | supplied c =>
    have no := (CoreSyntax.Call.Supplied.direct c.mode).different "fault" (by decide) (by decide)
    simp only [mapInstruction,Instruction.words,Id.run,pure,bind,Id.instMonad]
    constructor <;> simp [opcode,command,CoreSyntax.Call.Supplied.statement,CoreSyntax.Call.Supplied.body,no]
    intros; exact .call
  | invoke c =>
    have read (xs : List String) := CoreSyntax.Body.statement_plain (ws := xs) (w := "call") (by decide)
    simp only [mapInstruction,Instruction.words,Id.run,pure,bind,Id.instMonad]
    constructor <;> simp [opcode,command,read]
    intros; exact .call

theorem Same.explicit_ (kept : Same words result) (fault : command result = ["fault"]) : result = words :=
  kept.fault (by rw [←kept.op]; simp [opcode,fault])

end ViveProofs.Diagnostics.Captured
