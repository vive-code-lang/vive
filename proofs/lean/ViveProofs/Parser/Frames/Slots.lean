-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Declaration
import ViveProofs.Parser.Declarations.Collect
import ViveProofs.Parser.Frames.Stream
import ViveProofs.Grammar.Identifier
import ViveProofs.Text.Prefix

/-! Two consecutive place names introduce a shared type. A lone
    compound operand retains its spelling, including frame references. -/
namespace ViveProofs.Parser.Frames
open Vive.Surface (Cursor Token)
open Vive.Surface.Frame (formalName formalSlot formalSlots symbolText parseWord)
open Declarations (Series manyWhile_iff)
open Operands (Word word_iff)

def IsName (t : Token) := Grammar.Lexical.Name (symbolText t) true

def Adjacent (s : Cursor) :=
  IsName (token s) ∧ IsName (token s (if (token s 1).text = "?" then 2 else 1))

def Place (s : Cursor) (field : String) (t : Cursor) :=
  let name := symbolText (token s)
  if (token (advance s)).text = "?" then field = name ++ "?" ∧ t = advance (advance s)
  else field = name ∧ t = advance s

private theorem place_iff : Reads formalSlot s name t ↔ Place s name t := by
  by_cases q : (token (advance s)).text = "?" <;>
    simp [formalSlot,Place,q,accept_bind,and_assoc,exists_and_left] <;> simp [eq_comm,and_comm]

theorem Place.span (h : Place s name t) : Span s t := by
  unfold Place at h
  split at h <;> rw [h.2]
  · exact Span.advance.trans .advance
  · exact .advance

private theorem places_live (h : Series (fun s => IsName (token s)) Place s names t) (start : Live s) : Live t := by
  induction h with
  | stop _ => exact start
  | @next s x s' xs t named slot _ ih =>
    have next : Live (advance s) := start.take (by
      intro end_
      simp only [IsName,←Grammar.Lexical.name_iff,symbolText,end_] at named
      have no : Vive.Identifier.valid "<eof>" true = false := by decide +kernel
      have plain : ¬"<eof>".startsWith "`" := by rw [Text.startsWith_iff]; simp
      simp [plain,no] at named)
    unfold Place at slot
    split at slot <;> rw [slot.2] at ih
    · rename_i q
      exact ih (next.take (by simp [q]))
    · exact ih next

inductive Slots (s : Cursor) : List String → Cursor → Prop
  | single (no : ¬Adjacent s) (word : Word [",",")"] s name t) : Slots s [name] t
  | group (yes : Adjacent s) (names : Series (fun s => IsName (token s)) Place s xs u)
      (colon : (token u).text = ":") (type : Word [",",")"] (advance u) ty t) :
      Slots s (xs.map (fun n => n ++ ":" ++ ty)) t

private theorem read_slots : Reads formalSlots s fs t ↔
    (¬Adjacent s ∧ ∃ n, Reads (parseWord [",",")"]) s n t ∧ [n] = fs) ∨
    (Adjacent s ∧ ∃ xs : Array String, ∃ u, Series (fun s => IsName (token s)) Place s xs.toList u ∧
      (token u).text = ":" ∧ ∃ ty, Reads (parseWord [",",")"]) (advance u) ty t ∧
      xs.toList.map (fun n => n ++ ":" ++ ty) = fs) := by
  by_cases q : (token s 1).text = "?" <;>
    simp [formalSlots,formalName,manyWhile_iff place_iff,Grammar.Lexical.name_iff,
      Adjacent,IsName,q,reads_ite,and_assoc,exists_and_left] <;> exact or_comm

theorem Slots.read (h : Slots s names t) : Reads formalSlots s names t := by
  cases h with
  | single no word => exact read_slots.mpr (.inl ⟨no,_,word.reads,rfl⟩)
  | @group xs _ _ _ yes names colon ty => exact read_slots.mpr (.inr ⟨yes,xs.toArray,_,names,colon,_,ty.reads,rfl⟩)

theorem Slots.span (h : Slots s names t) : Span s t := by
  cases h with
  | single _ word => exact (Operands.progress word.reads).1
  | group _ names _ ty => exact (names.span Place.span).trans (Span.advance.trans (Operands.progress ty.reads).1)

theorem slots_transfer : Transfer (Reads formalSlots) Slots := by
  intro s names t live read
  rcases read_slots.mp read with ⟨no,_,w,rfl⟩ | ⟨yes,_,_,xs,colon,_,w,rfl⟩
  · have word := (word_iff live).mp w
    exact ⟨.single no word,word.ended live⟩
  · have after := (places_live xs live).take (by simp [colon])
    have ty := (word_iff after).mp w
    exact ⟨.group yes xs colon ty,ty.ended after⟩

end ViveProofs.Parser.Frames
