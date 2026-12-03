-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Targets
import ViveProofs.CoreSyntax.Body.Label

/-! Renaming target operands retains the actual label, opcode and complete fault row. -/
namespace ViveProofs.Diagnostics.Captured
open Vive.Core

open Vive.Source (statement Instruction)
open Vive.Source.Targets

private theorem indices_pos (words : List String) : 0 ∉ indices words := by
  unfold indices
  split <;> simp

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

/-- Rewriting application targets preserves the label and opcode.
    Lines with a fault opcode are carried verbatim. -/
structure Same (old revised : List String) : Prop where
  mark : (statement revised).1 = (statement old).1
  op : opcode revised = opcode old
  fault : opcode old = some "fault" → revised = old

theorem application (words : List String) (f : String → Id String) :
    Same words (mapApplications words f).run := by
  unfold mapApplications
  cases src : statement words with
  | mk label body =>
    dsimp only
    split
    · exact ⟨rfl,rfl,fun _ => rfl⟩
    rename_i targets
    let after_ := (forIn (indices body) body.toArray (update f)).run.toList
    change Same words (pack label after_)
    have head : after_.head? = body.head? := by
      simpa [after_,List.head?_eq_getElem?] using zero (f := f) body.toArray _ (indices_pos body)
    have parsed := assembled (CoreSyntax.Body.statement_iff.mp src) head
    refine ⟨by rw [parsed,src],by simp [opcode,command,parsed,src,head],?_⟩
    intro bad
    simp only [opcode,command,src] at bad
    simp [noTarget body bad] at targets

theorem instruction (ins : Instruction) (f : String → Id String) :
    Same ins.words ((mapInstruction ins f).run.words) := by
  cases ins with
  | text ws => exact application ws _
  | invoke c =>
    have read (xs : List String) := CoreSyntax.Body.statement_plain (ws := xs) (w := "call") (by decide)
    simp only [mapInstruction,Instruction.words,Id.run,pure,bind,Id.instMonad]
    constructor <;> simp [opcode,command,read]

theorem Same.explicit_ (kept : Same words result) (fault : command result = ["fault"]) : result = words :=
  kept.fault (by rw [←kept.op]; simp [opcode,fault])

end ViveProofs.Diagnostics.Captured
