-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts
import ViveProofs.CoreSyntax.Body.Label

/-! Group expansion changes call operands. Source labels, addresses
    and all other commands survive exactly, including faults. -/
namespace ViveProofs.CoreSyntax.Layouts
open Vive.Source (Line statement)
open Vive.Frontend.Layouts (bindWords bindingLines)
open Vive.Core (Result)
open Body (Statement)

def DirectCall (op : String) :=
  op ∈ ["call","tail","call.isolated"] ∨ ∃ suffix, op.toList = "call.permit[".toList ++ suffix

theorem directCall_iff : Vive.Frontend.Layouts.directCall w ↔ DirectCall w := by
  rw [Vive.Frontend.Layouts.directCall,Bool.or_eq_true,List.contains_iff_mem,Text.startsWith_iff]; rfl

def Calling (op : String) := DirectCall op ∨ op ∈ ["fork","dispatch","taildispatch","parallel"]

private theorem not_fault : ¬Calling "fault" := by
  rintro ((h | ⟨_,e⟩) | h)
  · simp at h
  · cases e
  · simp at h

def Command (a b : List String) :=
  b = a ∨ ∃ name, Calling name ∧ a.head? = some name ∧ b.head? = some name

theorem Command.first (h : Command a b) : b.head? = a.head? := by
  rcases h with rfl | ⟨_,_,x,y⟩
  · rfl
  · exact y.trans x.symm

theorem Command.trans (h : Command a b) (g : Command b c) : Command a c := by
  rcases g with rfl | ⟨name,known,y,z⟩
  · exact h
  · exact .inr ⟨name,known,h.first.symm.trans y,z⟩

theorem Command.fault (h : Command a b) : b = ["fault"] ↔ a = ["fault"] := by
  rcases h with rfl | ⟨_,known,x,y⟩
  · rfl
  · constructor
    · rintro rfl; cases y; exact (not_fault known).elim
    · rintro rfl; cases x; exact (not_fault known).elim

theorem bind_command (h : bindWords frames names words = .ok out) : Command words out := by
  unfold bindWords at h
  cases words with
  | nil => cases h; exact .inl rfl
  | cons w ws =>
    dsimp only at h
    split at h
    · rename_i known
      obtain ⟨_,_,h⟩ := Result.bind_ok h
      cases h
      exact .inr ⟨w,by simpa [Calling,directCall_iff] using known,rfl,rfl⟩
    · cases h; exact .inl rfl

def attach (label : Option String) (words : List String) := (label.map (· ++ ":")).toList ++ words

theorem attach_label (s : Statement ws label a) (cmd : Command a b) : statement (attach label b) = (label,b) := by
  apply Body.statement_iff.mpr
  have first := cmd.first
  cases s with
  | empty => cases b with
    | nil => exact .empty
    | cons => cases first
  | unmarked plain =>
    cases b with
    | nil => cases first
    | cons y ys =>
      cases Option.some.inj first
      exact .unmarked plain
  | marked => exact .marked rfl

structure Authored (a b : Line) : Prop where
  number : b.number = a.number
  file : b.file = a.file
  column : b.column = a.column
  label : (statement b.words).1 = (statement a.words).1
  command : Command (statement a.words).2 (statement b.words).2

theorem Authored.refl (a : Line) : Authored a a := ⟨rfl,rfl,rfl,rfl,.inl rfl⟩

theorem Authored.trans (h : Authored a b) (g : Authored b c) : Authored a c :=
  ⟨g.number.trans h.number,g.file.trans h.file,g.column.trans h.column,g.label.trans h.label,h.command.trans g.command⟩

theorem binding (h : bindingLines frames names a = .ok b) : Authored a b := by
  unfold bindingLines at h
  cases form : a.content with
  | invoke c =>
    simp only [form] at h
    obtain ⟨_,_,h⟩ := Result.bind_ok h
    cases h
    refine ⟨rfl,rfl,rfl,?_,?_⟩
    all_goals
      simp only [Line.words,form,Vive.Source.Instruction.words,Body.statement_plain (w := "call") (by decide)]
    exact .inr ⟨"call", by simp [Calling,DirectCall],rfl,rfl⟩
  | text =>
    simp only [form,pure_bind] at h
    cases src : statement a.words with
    | mk label words =>
      rw [src] at h
      obtain ⟨out,bind,h⟩ := Result.bind_ok h
      cases h
      have cmd := bind_command bind
      have join := attach_label (Body.statement_iff.mp src) cmd
      refine ⟨rfl,rfl,rfl,?_,?_⟩
      · change (statement (attach label out)).1 = _
        rw [join,src]
      · change Command _ (statement (attach label out)).2
        rwa [join,src]

end ViveProofs.CoreSyntax.Layouts
