-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Inputs
import ViveProofs.Parser.Family.Value
import ViveProofs.Parser.Family.Series

/-! A positional group reads the same nonempty series of cells as a
    static row. Every additional cell begins at a recorded gap. -/
namespace ViveProofs.Parser.Layout.Inputs
open Vive.Surface
open Frame.Logical.Arguments

def Cell (s : Cursor) (i : Nat) (t : Cursor) :=
  ¬Frame.Logical.Arguments.reserved (token s).text ∧ s.pos = i ∧
    ∃ value u fields, Family.Value s value u ∧ Fields u fields t

def More (seams : Gaps) (g : Group) (s : Cursor) (b : Bool) (t : Cursor) :=
  (!g.closed s.tokens s.pos && seams.contains s.pos) = b ∧ s = t

theorem cell_iff : Reads cell s i t ↔ Cell s i t := by
  simp [cell,Cell,reads_ite,reads_discard,Family.value_iff,referenceFields_iff,and_assoc,exists_and_left]
  intro _
  constructor
  · rintro ⟨a,u,v,⟨_,xs,fields,_⟩,pos⟩; exact ⟨pos,a,u,v,xs,fields⟩
  · rintro ⟨pos,a,u,v,xs,fields⟩; exact ⟨a,u,v,⟨_,xs,fields,rfl⟩,pos⟩

theorem more_iff : Reads (more seams g) s b t ↔ More seams g s b t := by simp [more,More,eq_comm,and_assoc,exists_and_left,and_comm]

theorem cells_iff : Reads (cells seams g) s xs t ↔ Family.Series Cell (More seams g) s xs.toList t :=
  Family.series_as cell_iff more_iff

theorem span (h : Family.Series Cell (More seams g) s xs t) : Span s t ∧ s.pos < t.pos := by
  apply Family.Series.span h
  · intro a i b cell
    obtain ⟨_,_,_,_,_,value,fields⟩ := cell
    exact ⟨value.span.1.trans fields.span,Nat.lt_of_lt_of_le value.span.2 fields.span.forward⟩
  · intro a flag b sep
    rw [sep.2]
    exact .refl

theorem starts (h : Family.Series Cell (More seams g) s xs t) :
    xs.head? = some s.pos ∧ ∀ k ∈ xs.drop 1, seams.contains k := by
  induction h with
  | last item _ => simp [←item.2.1]
  | @next s x u v ys t item sep rest ih =>
    constructor
    · simp [←item.2.1]
    · cases ys with
      | nil => simp
      | cons first more =>
        have hit : seams.contains first := by
          have : first = v.pos := by simpa using ih.1
          rw [this,←sep.2]
          exact (Bool.and_eq_true_iff.mp sep.1).2
        simpa using And.intro hit ih.2

end ViveProofs.Parser.Layout.Inputs
