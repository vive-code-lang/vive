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

private theorem indices_pos (words : List String) : 0 ∉ indices words := by
  unfold indices
  split <;> simp [List.mem_range'] <;> omega

private def update (f : String → Id String) (i : Nat) (xs : Array String) : Id (ForInStep (Array String)) := do
  let some v := xs[i]? | return .yield xs
  return .yield (xs.set! i (← f v))

private theorem zero (xs : Array String) (is : List Nat) (h : 0 ∉ is) :
    (forIn is xs (update f)).run[0]? = xs[0]? := by
  induction is generalizing xs with
  | nil => rfl
  | cons i is ih =>
    simp only [List.mem_cons,not_or] at h
    rw [List.forIn_cons]
    unfold update
    cases xs[i]? with
    | none => exact ih xs h.2
    | some v =>
      change (forIn is (xs.set! i (f v)) (update f)).run[0]? = _
      rw [ih _ h.2,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
      simp [h.1,Ne.symm h.1]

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

private theorem single (f : String → Id String) (xs : List String) :
    Retargeted (op :: xs) (forIn [1] (op :: xs).toArray (update f)).run.toList := by
  cases xs with
  | nil => exact .same
  | cons y ys =>
    have head_ : (op::y::ys).toArray[1]? = some y := by simp
    rw [List.forIn_cons]
    unfold update
    rw [head_]
    change Retargeted _ ((op::y::ys).toArray.set! 1 (f y).run).toList
    simp only [Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds,List.toList_toArray]
    exact .call

theorem indexing (mode : Direct op) (head_ : (words : List String).head? = some op) : indices words = [1] := by
  have off {w : String} (e : some w = some op) (n : w ∉ ["call","tail","call.isolated"])
      (bad : w.toList.take 12 ≠ "call.permit[".toList) : False :=
    mode.different w n bad (Option.some.inj e).symm
  unfold indices
  split
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 => rfl
  case h_7 | h_8 | h_9 | h_10 | h_11 | h_12 => exact (off head_ (by decide) (by decide)).elim
  case h_13 word tail nc ni nt a b c d e f g h i =>
    cases Option.some.inj head_
    rcases mode with h | pre
    · simp at h
      exact (h.elim nc (fun cases_ => cases_.elim nt ni)).elim
    · rw [Text.isPrefixOf_eq,if_pos ((Text.startsWith_iff ..).mpr pre)]
  case h_14 => cases head_


private theorem arguments (mode : Direct op) (head_ : (ws : List String).head? = some op) :
    Retargeted ws (forIn (indices ws) ws.toArray (update f)).run.toList := by
  rw [indexing mode head_]
  cases ws with
  | nil => cases head_
  | cons _ _ => exact single ..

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
    let after_ := (forIn (indices body) body.toArray (update f)).run.toList
    change Same words (pack label after_)
    have head : after_.head? = body.head? := by
      simpa [after_,List.head?_eq_getElem?] using zero (f := f) body.toArray _ (indices_pos body)
    have parsed := assembled (CoreSyntax.Body.statement_iff.mp src) head
    refine ⟨by rw [parsed,src],by simp [opcode,command,parsed,src,head],?_,?_⟩
    · intro bad
      simp only [opcode,command,src] at bad
      simp [noTarget body bad] at targets
    · intro k d found
      simp only [opcode,command,src] at found
      simp only [command,src,parsed]
      exact arguments d found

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
