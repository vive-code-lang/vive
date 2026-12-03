-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Provider.Operand
import ViveProofs.CoreSyntax.Header.Clauses
import ViveProofs.Text.Split

/-! The subject names the effect operand and optionally one
    mode operand. Each ordinal identifies its physical slot. -/
namespace ViveProofs.CoreSyntax.Physical.Provider
open Vive.Core (Slot)
open Vive.Frontend.Provider (inputs)
open Text (Delimited)
open Header (bind_iff)

abbrev Position := Nat × Slot

inductive Selection (args : List Slot) (text : String) : Position → Option Position → Prop
  | single (src : Delimited ':' text.toList [name]) (item : First name args i s) : Selection args text (i,s) none
  | pair (src : Delimited ':' text.toList [name,mode]) (item : First name args i s) (flag : First mode args j t) :
      Selection args text (i,s) (some (j,t))

theorem inputs_iff : inputs args text = .ok (pick,flag) ↔ Selection args text pick flag := by
  constructor
  · intro h
    unfold inputs at h
    split at h
    · rename_i name words
      obtain ⟨⟨i,s⟩,read,done⟩ := bind_iff.mp h
      cases done
      exact .single ((Text.splitOn_iff text ':').mp words) (operand_iff.mp read)
    · rename_i name mode words
      obtain ⟨⟨i,s⟩,read,done⟩ := bind_iff.mp h
      obtain ⟨⟨j,t⟩,readFlag,done⟩ := bind_iff.mp done
      cases done
      exact .pair ((Text.splitOn_iff text ':').mp words) (operand_iff.mp read) (operand_iff.mp readFlag)
    · contradiction
  · intro h
    have split_ (xs) : text.splitOn ":" = xs ↔ Delimited ':' text.toList xs := Text.splitOn_iff text ':'
    cases h with
    | single src item => simp [inputs,(split_ _).mpr src,operand_iff.mpr item,bind,Except.bind,pure,Except.pure]
    | pair src item flag =>
      simp [inputs,(split_ _).mpr src,operand_iff.mpr item,operand_iff.mpr flag,bind,Except.bind,pure,Except.pure]

theorem Selection.target (s : Selection args text slot mode) : args[slot.1]? = some slot.2 := by
  cases s with
  | single _ h | pair _ h _ => exact h.atIndex.1

theorem Selection.mode (s : Selection args text slot (some flag)) : args[flag.1]? = some flag.2 := by
  cases s with | pair _ _ h => exact h.atIndex.1

end ViveProofs.CoreSyntax.Physical.Provider
