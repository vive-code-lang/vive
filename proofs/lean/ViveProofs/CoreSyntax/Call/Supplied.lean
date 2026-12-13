-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Call.Limit
import ViveProofs.CoreSyntax.Call.Mode
import ViveProofs.CoreSyntax.Body.Label

/-! A call with an expanded frame cut has its own operand boundary.
    Its optional source label and operator retain their exact spelling
    as names, slots and continuation labels are resolved. -/
namespace ViveProofs.CoreSyntax.Call.Supplied
open Vive.Source (SuppliedCall CallMode Instruction)

theorem direct (m : CallMode) : Direct m.word := by
  cases m <;> simp [Direct,CallMode.word,String.toList]

theorem plain (m : CallMode) : ¬m.word.endsWith ":" := by
  rw [Text.endsWith_iff]
  rintro ⟨pre,e⟩
  have last := congrArg (fun xs => xs.getLast?) e
  cases m <;> simp [CallMode.word,String.toList,List.getLast?_cons] at last

theorem recognized (e : CallMode.parse? op = some m) : m.word = op := by
  unfold CallMode.parse? at e
  split at e
  case h_4 =>
    rw [Text.isPrefixOf_eq] at e
    split at e
    · rename_i ok
      cases Option.some.inj e
      obtain ⟨body,h⟩ := (Permissions.encloses op).mp ok
      rw [h.inside]
      exact String.ext h.symm
    · cases e
  all_goals cases e; rfl

theorem read_mode (m : CallMode) : CallMode.parse? m.word = some m := by
  cases m
  case ordinary | isolated | tail => rfl
  rename_i body
  have bound : Permissions.enclosed (CallMode.permit body).word body := by simp [Permissions.enclosed,CallMode.word,String.toList]
  unfold CallMode.parse?
  split
  case h_4 =>
    rw [Text.isPrefixOf_eq, if_pos ((Permissions.encloses _).mpr ⟨_,bound⟩),bound.inside]
  all_goals
    rename_i eq
    rw [eq] at bound
    cases bound

theorem recognized_iff : CallMode.parse? op = some m ↔ op = m.word :=
  ⟨fun h => (recognized h).symm,fun h => h.symm ▸ read_mode m⟩

def raw (c : SuppliedCall) := if c.marked then "with" :: c.args else c.args
def body (c : SuppliedCall) := c.mode.word :: c.target :: (raw c ++ c.suffix)

theorem statement (c : SuppliedCall) : Vive.Source.statement c.words = (c.label,body c) := by
  change Vive.Source.statement ((c.label.map (· ++ ":")).toList ++ body c) = _
  cases c.label with
  | none => simp [body,Vive.Source.statement,plain]
  | some _ => exact Body.statement_iff.mpr (.marked rfl)

theorem unmarked (h : Vive.Source.statement i.words = (label,ws)) :
    (Instruction.unmarked ws i).words = ws := by
  cases i with
  | text | invoke => rfl
  | supplied c =>
    rw [Instruction.words,statement] at h
    exact (Prod.mk.inj h).2

theorem before_unmarked (i : Instruction) : (i.unmarked ws).before args = i.before args := by
  cases i <;> rfl

theorem normalized (i : Instruction) : ∃ rest, (i.asCall target args []).words = "call" :: target :: rest ∧
    (i.asCall target args []).before rest = i.before args := by
  cases i with
  | supplied c => exact ⟨_,rfl,rfl⟩
  | _ => exact ⟨args,by simp [Instruction.asCall,Instruction.words],rfl⟩

theorem callee (s : (c : SuppliedCall).words = "call" :: target :: args) : c.target = target := by
  have eq := statement c
  rw [s,Body.statement_plain (w := "call") (by decide)] at eq
  exact (List.cons.inj (List.cons.inj (Prod.mk.inj eq.symm).2).2).1

end ViveProofs.CoreSyntax.Call.Supplied
