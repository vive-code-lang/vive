-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Declaration
import ViveProofs.Parser.Headers.States
import ViveProofs.CoreSyntax.Header.Fields
import ViveProofs.Parser.Frames.Stream
import ViveProofs.Grammar.Identifier
import ViveProofs.Text.Prefix

/-! One or more places can share an annotation. Frame references
    and grants retain their spelling. -/
namespace ViveProofs.Parser.Frames
open Vive.Surface (Cursor Token Parse)
open Vive.Source (SlotMode Field)
open CoreSyntax.Header (EntryItem field_iff)
open Vive.Surface.Frame (formalName formalSlot formalSlots symbolText parseWord typeOperand)
open Vive.Surface.Frame.Logical (typeWord)
open Declarations (Series manyWhile_iff)
open Operands (Operand typeOperand_iff operand_word)

def IsName (t : Token) := Grammar.Lexical.Name (symbolText t) true

def Annotated (s : Cursor) :=
  let next := token s (if (token s 1).text = "?" then 2 else 1)
  IsName (token s) ∧ (IsName next ∨ next.text = ":")

def Place (s : Cursor) (field : String × Bool) (t : Cursor) :=
  ¬Headers.hasMode s ∧
  let name := symbolText (token s)
  if (token (advance s)).text = "?" then field = (name,true) ∧ t = advance (advance s)
  else field = (name,false) ∧ t = advance s

private theorem place_iff : Reads formalSlot s name t ↔ Place s name t := by
  unfold formalSlot Place
  rw [Headers.inputName_bind]
  refine and_congr (by simp) ?_
  by_cases q : (token (advance s)).text = "?" <;>
    simp [q,accept_bind,and_assoc,exists_and_left] <;> simp [eq_comm,and_comm]

theorem Place.span (h : Place s name t) : Span s t := by
  obtain ⟨_,h⟩ := h
  split at h <;> rw [h.2]
  · exact Span.advance.trans .advance
  · exact .advance

private theorem places_live (h : Series (fun s => IsName (token s)) Place s names t) (start : Live s) : Live t := by
  induction h with
  | stop _ => exact start
  | @next s x s' xs t named slot _ ih =>
    have next : Live (advance s) := start.take (by
      intro end_
      simp only [IsName,←Grammar.Lexical.name_iff,symbolText,Vive.Surface.Token.unquoted,end_] at named
      have no : Vive.Identifier.valid "<eof>" true = false := by decide +kernel
      have plain : "<eof>".front ≠ '`' := by decide +kernel
      simp [plain,end_,no] at named)
    obtain ⟨_,slot⟩ := slot
    split at slot <;> rw [slot.2] at ih
    · rename_i q
      exact ih (next.take (by simp [q]))
    · exact ih next

def Single (s : Cursor) (name : String) (t : Cursor) :=
  if (token s).text = "%" then Headers.State s name t
  else
    let stops := if (token s).text = "@" then [",",")"] else [":",",",")"]
    ∃ raw u ty, Operands.TypeOperand stops s raw u ∧ Headers.Annotation [")"] u ty t true ∧
      ty.elim raw (fun a => raw ++ ":" ++ a) = name

theorem single_iff : Reads Vive.Surface.Frame.slotWord s n t ↔ Single s n t := by
  by_cases state : (token s).text = "%" <;>
    simp [Vive.Surface.Frame.slotWord,Single,state,Headers.state_iff,typeOperand_iff,Headers.annotation_iff,and_assoc,exists_and_left]

theorem Single.span (h : Single s n t) : Span s t := by
  unfold Single at h
  split at h
  · exact h.span
  · obtain ⟨_,_,_,operand,ann,_⟩ := h
    exact operand.span.trans ann.span

inductive Slots (mode : SlotMode) (s : Cursor) : List Field → Cursor → Prop
  | single (no : ¬Annotated s) (word : Single s name t) (field : EntryItem name mode out) : Slots mode s [out] t
  | group (yes : Annotated s) (names : Series (fun s => IsName (token s)) Place s xs u)
      (colon : (token u).text = ":") (type : Headers.TypeWord [",",")"] (advance u) ty t true) :
      Slots mode s (xs.map fun (n,v) => CoreSyntax.Header.typed n ty v mode) t

private theorem read_slots : Reads (formalSlots mode) s fs t ↔
    (¬Annotated s ∧ ∃ n u, Single s n u ∧ ∃ f, EntryItem n mode f ∧ u = t ∧ [f] = fs) ∨
    (Annotated s ∧ ∃ xs : Array (String × Bool), ∃ u, Series (fun s => IsName (token s)) Place s xs.toList u ∧
      (token u).text = ":" ∧ ∃ ty, Reads (typeWord [",",")"] true) (advance u) ty t ∧
      xs.toList.map (fun (n,v) => CoreSyntax.Header.typed n ty v mode) = fs) := by
  by_cases q : (token s 1).text = "?" <;>
    simp [formalSlots,lift_iff,field_iff,CoreSyntax.Header.typed,Vive.Source.Signature.typed,single_iff,formalName,
      manyWhile_iff place_iff,Grammar.Lexical.name_iff,Annotated,IsName,q,reads_ite,and_assoc,exists_and_left] <;> exact or_comm

theorem Slots.read (h : Slots mode s fs t) : Reads (formalSlots mode) s fs t := by
  cases h with
  | single no word f => exact read_slots.mpr (.inl ⟨no,_,_,word,_,f,rfl,rfl⟩)
  | @group xs _ _ _ yes names colon ty =>
    exact read_slots.mpr (.inr ⟨yes,xs.toArray,_,names,colon,_,Headers.typeWord_iff.mpr ty,rfl⟩)

theorem Slots.span (h : Slots mode s fs t) : Span s t := by
  cases h with
  | single _ word _ => exact word.span
  | group _ names _ ty => exact (names.span Place.span).trans (Span.advance.trans ty.span)

theorem slots_iff : Reads (formalSlots mode) s fs t ↔ Slots mode s fs t := by
  refine ⟨?_, Slots.read⟩
  rw [read_slots]
  rintro (⟨no,_,_,w,_,f,rfl,rfl⟩ | ⟨yes,_,_,xs,colon,_,w,rfl⟩)
  · exact .single no w f
  · exact .group yes xs colon (Headers.typeWord_iff.mp w)

private theorem name_live (h : Headers.Symbol s n t) (live : Live s) : Live t := by
  obtain ⟨⟨_,_,rfl⟩,valid,rfl⟩ := h
  apply live.take
  intro bad
  have no : Vive.Identifier.valid "<eof>" true = false := by decide +kernel
  have public_ : Vive.Identifier.privateName "<eof>" = false := by decide +kernel
  have plain : "<eof>".front ≠ '`' := by decide +kernel
  simp [←Grammar.Lexical.name_iff,Vive.Surface.Token.operandName,Vive.Surface.Token.privateSpelling?,
    Vive.Surface.Token.unquoted,bad,public_,plain,no] at valid

private theorem state_live (h : Headers.State s n t) (live : Live s) : Live t := by
  obtain ⟨pct,_,⟨name,rest⟩,bind⟩ := h
  have start := name_live name (live.take (by simp [pct]))
  clear name bind
  induction rest with
  | stop => exact start
  | next dot field _ ih => exact ih (name_live field (start.take (by simp [dot])))

private theorem type_live (ty : Headers.TypeWord stop s a t true) (start : Live s) : Live t := by
  obtain ⟨_,⟨xs,seg,scan,_,eq⟩,_⟩ := ty
  exact ((operand_word (text := Operands.render xs) start).mp ⟨xs,seg,scan,rfl,eq⟩).ended start

theorem Slots.live (h : Slots mode s fs t) (start : Live s) : Live t := by
  cases h with
  | single _ word _ =>
    unfold Single at word
    split at word
    · exact state_live word start
    · obtain ⟨_,u,_,⟨operand,_⟩,ann,_⟩ := word
      have live : Live u := ((operand_word start).mp operand).ended start
      cases ann with
      | inferred => exact live
      | given colon ty => exact type_live ty (live.take (by simp [colon]))
  | group _ names colon ty =>
    exact type_live ty ((places_live names start).take (by simp [colon]))

end ViveProofs.Parser.Frames
