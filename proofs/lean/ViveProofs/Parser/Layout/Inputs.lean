-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Inputs
import ViveProofs.Parser.Arguments.Fill
import ViveProofs.Parser.Family.Value
import ViveProofs.Parser.Family.Series

/-! A positional group reads the same nonempty series of cells as a
    static row. Every additional cell begins at a gap in the source. -/
namespace ViveProofs.Parser.Layout.Inputs
open Vive.Surface
open Frame.Logical.Arguments

def Payload (s t : Cursor) :=
  ¬Frame.Logical.Arguments.reserved (token s).text ∧
    if placeWord (token s).text then
      ∃ u xs v, Fields (advance s) xs u ∧ Family.Qualified false (spelling (token s).text xs) u v t
    else
      ∃ value u fields, Family.Value s value u ∧ DeclaredFields u fields t

def Content (g : Group) (s t : Cursor) :=
  if (token s).text = ".." then
    if g.named s.tokens (s.pos+1) then advance s = t
    else ¬s.hasOperandLabel ∧ ∃ e, Remaining s e t
  else if g.named s.tokens s.pos then ∃ key u, OperandLabel s key u ∧ Payload u t
  else Payload s t

def Cell (g : Group) (s : Cursor) (i : Nat) (t : Cursor) := Content g s t ∧ s.pos = i

def More (g : Group) (s : Cursor) (b : Bool) (t : Cursor) :=
  (!g.closed s.tokens s.pos && seam s.tokens s.pos) = b ∧ s = t

theorem payload_iff {x : Unit} : Reads payload s x t ↔ Payload s t := by
  cases x
  by_cases place : placeWord (token s).text <;>
    simp [payload,Payload,place,reads_ite,reads_discard,selectorFields_iff,referenceFields_iff,
      Family.qualified_iff,Family.value_iff,and_assoc,exists_and_left] <;> intro _ <;> constructor
  · rintro ⟨_,u,⟨xs,fields,rfl⟩,v,q⟩; exact ⟨u,xs,fields,v,q⟩
  · rintro ⟨u,xs,fields,v,q⟩; exact ⟨_,u,⟨xs,fields,rfl⟩,v,q⟩
  · rintro ⟨a,u,v,_,xs,fields,_⟩; exact ⟨a,u,v,xs,fields⟩
  · rintro ⟨a,u,v,xs,fields⟩; exact ⟨a,u,v,_,xs,fields,rfl⟩

theorem cell_iff : Reads (cell g) s i t ↔ Cell g s i t := by
  by_cases gap : (token s).text = ".."
  · by_cases bare : g.named s.tokens (s.pos+1)
    · simp [cell,Cell,Content,gap,bare,reads_ite,reads_discard,and_assoc,exists_and_left]
    · have root := operandName_self (token s) (by rw [gap]; decide)
      by_cases colon : s.hasOperandLabel <;>
        simp [cell,Cell,Content,gap,bare,colon,reads_ite,reads_discard,argument_iff,CallActual,OperandLabel,root,
          show ¬LabelName ".." by unfold LabelName; decide,exists_and_left,and_assoc]
  · by_cases label : g.named s.tokens s.pos <;>
      simp [cell,Cell,Content,gap,label,reads_ite,reads_discard,operandLabel_iff,payload_iff,and_assoc,exists_and_left]
    constructor
    · rintro ⟨_,⟨_,_,key⟩,body,i⟩; exact ⟨⟨_,_,_,key,body⟩,i⟩
    · rintro ⟨⟨_,_,_,key,body⟩,i⟩; exact ⟨_,⟨_,_,key⟩,body,i⟩

theorem Payload.span (h : Payload s t) : Span s t ∧ s.pos < t.pos := by
  obtain ⟨_,h⟩ := h
  split at h
  · obtain ⟨_,_,_,fields,value⟩ := h
    have rest := fields.span.trans value.span
    exact ⟨Span.advance.trans rest,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) rest.forward⟩
  · obtain ⟨_,_,_,value,fields⟩ := h
    exact ⟨value.span.1.trans fields.span,Nat.lt_of_lt_of_le value.span.2 fields.span.forward⟩

theorem Content.span (h : Content g s t) : Span s t ∧ s.pos < t.pos := by
  unfold Content at h
  split at h
  · have rest : Span (advance s) t := by
      split at h
      · subst t; exact .refl
      · obtain ⟨_,_,value⟩ := h; exact value.afterHead
    exact ⟨Span.advance.trans rest,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) rest.forward⟩
  · split at h
    · obtain ⟨_,_,label,payload⟩ := h
      exact ⟨label.span.trans payload.span.1,Nat.lt_of_le_of_lt label.span.forward payload.span.2⟩
    · exact h.span

theorem more_iff : Reads (more g) s b t ↔ More g s b t := by simp [more,More,eq_comm,and_assoc,exists_and_left,and_comm]

theorem cells_iff : Reads (cells g) s xs t ↔ Family.Series (Cell g) (More g) s xs.toList t :=
  Family.series_as cell_iff more_iff

theorem span (h : Family.Series (Cell g) (More g) s xs t) : Span s t ∧ s.pos < t.pos := by
  apply Family.Series.span h
  · intro a i b cell
    exact cell.1.span
  · intro a flag b sep
    rw [sep.2]
    exact .refl

theorem starts (h : Family.Series (Cell g) (More g) s xs t) :
    xs.head? = some s.pos ∧ ∀ k ∈ xs.drop 1, seam s.tokens k := by
  induction h with
  | last item _ => simp [←item.2]
  | @next s x u v ys t item sep rest ih =>
    constructor
    · simp [←item.2]
    · cases ys with
      | nil => simp
      | cons first more =>
        have hit : seam v.tokens first := by
          have : first = v.pos := by simpa using ih.1
          rw [this,←sep.2]
          exact (Bool.and_eq_true_iff.mp sep.1).2
        have same : v.tokens = s.tokens := by rw [←sep.2]; exact item.1.span.1.tokens
        simpa [same] using And.intro hit ih.2

end ViveProofs.Parser.Layout.Inputs
