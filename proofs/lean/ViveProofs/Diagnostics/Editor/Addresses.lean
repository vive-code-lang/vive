-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Diagnostics
import ViveProofs.Diagnostics.Address
import ViveProofs.Text.Prefix

/-! Recover the editor coordinates of a rendered diagnostic for a known source document. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

open Vive.Editor
open Vive.Surface.Frame LocatedMessage

def column : LocatedMessage.Address → Nat
  | .token c => c
  | .row | .declaration => 1

def complete (why : String) (at_ : LocatedMessage.Address) (n : Nat) :=
  match at_ with
  | .row | .declaration => True
  | .token _ => (Vive.Surface.Driver.diagnostic? (render none n at_ why)).isNone

theorem address (file why : String) (n : Nat) (at_ : LocatedMessage.Address) :
    let p := Problem.atAddress file n at_ why
    p.file = file ∧ p.line = n ∧ p.column = column at_ ∧ (complete why at_ n → p.message = why) := by
  cases at_ <;> simp [Problem.atAddress,column,complete]
  split <;> simp_all

private theorem text (s : String) : toString s = s := rfl

theorem starts (file why : String) (n : Nat) (at_ : LocatedMessage.Address) :
    (render (some file) n at_ why).startsWith file := by
  apply (Text.startsWith_iff _ _).mpr
  cases at_ <;> simp [render,text,String.append_assoc] <;> exact ⟨_,rfl⟩

theorem forFile (file why : String) (n : Nat) (at_ : LocatedMessage.Address) :
    LocatedMessage.forFile (render (some file) n at_ why) file = some ⟨file,n,at_,why⟩ := by
  simp [LocatedMessage.forFile,guard,starts,Address.read_render]

theorem recognized (h : LocatedMessage.forFile msg file = some p) : p.file = file ∧ msg.startsWith file := by
  cases h_ : msg.startsWith file <;> simp [LocatedMessage.forFile,guard,h_,Option.bind_eq_some] at h
  obtain ⟨n,at_,why,_,rfl⟩ := h
  exact ⟨rfl,rfl⟩

/-- Two recognized names of the same length consist of the same
    characters at the start of the diagnostic. -/
theorem same_length (hx : LocatedMessage.forFile msg x = some p) (hy : LocatedMessage.forFile msg y = some q)
    (len : x.length = y.length) : x = y := by
  obtain ⟨a,ha⟩ := (Text.startsWith_iff msg x).mp (recognized hx).2
  obtain ⟨b,hb⟩ := (Text.startsWith_iff msg y).mp (recognized hy).2
  have same := congrArg (List.take x.length) (ha.symm.trans hb)
  change x.toList.length = y.toList.length at len
  change (x.toList ++ a).take x.toList.length = (y.toList ++ b).take x.toList.length at same
  rw [List.take_left,len,List.take_left] at same
  exact congrArg String.mk same

end ViveProofs.Diagnostics.Editor
