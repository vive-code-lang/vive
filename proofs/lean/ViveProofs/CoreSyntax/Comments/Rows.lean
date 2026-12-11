-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Comments.Effect
import ViveProofs.Text.Split

/-! The collection and expansion passes receive one common view.
    Every line in it has the original scalar width and ordinal.
    The accompanying mask gives the starts inside multiline comments. -/
namespace ViveProofs.CoreSyntax.Comments
open Vive.Source.Comments (templateRows)
open Text (Delimited splitOn_iff)

def Input (source : String) (lines : Array String) :=
  ∃ spans visible, Inventory source spans ∧ Render 0 spans source.toList visible ∧ Delimited '\n' visible lines.toList

theorem rows_iff : (templateRows source).1 = rows ↔ Input source rows := by
  let visible := (Vive.Source.Comments.inspect source).templateText source
  change (visible.splitOn "\n").toArray = rows ↔ _
  constructor
  · rintro rfl
    exact ⟨_,visible.toList,inventory_iff.mp rfl,view source,(splitOn_iff visible '\n').mp rfl⟩
  · rintro ⟨spans,shown,inventory,render,lines⟩
    have eq : visible = String.mk shown := templateText_iff.mpr ⟨spans,inventory,render⟩
    rw [eq]
    exact congrArg List.toArray ((splitOn_iff (String.mk shown) '\n').mpr lines)

theorem hidden_rows : (templateRows source).2.contains i ↔ Masked source i := hidden_iff _

def Protected (source : String) (i : Nat) :=
  Masked source i ∨ (Vive.Source.Catalog.literalRows (templateRows source).1 id (templateRows source).2).contains i

theorem template_mask : (Vive.Source.Comments.templateMask (templateRows source)).contains i ↔ Protected source i := by
  simp only [Vive.Source.Comments.templateMask,Std.HashSet.contains_insertMany_list,Bool.or_eq_true,hidden_rows,Protected]

private def widths (start : Nat) : List Bool → List Nat
  | [] => [start]
  | true :: xs => start :: widths 0 xs
  | false :: xs => widths (start+1) xs

private theorem skipped {src : List Char} (plain : '\n' ∉ src) :
    widths n (src.map (· == '\n') ++ rest) = widths (n+src.length) rest := by
  induction src generalizing n with
  | nil => simp
  | cons c xs ih =>
    simp only [List.mem_cons,not_or] at plain
    have miss : (c == '\n') = false := beq_eq_false_iff_ne.mpr (Ne.symm plain.1)
    simp [widths,miss,ih plain.2,Nat.add_comm,Nat.add_left_comm]

private theorem counted (fields : Delimited '\n' chars rows) :
    rows.map String.length = widths 0 (chars.map (· == '\n')) := by
  induction fields with
  | @last xs plain =>
    rw [←List.append_nil (xs.map (· == '\n')),skipped plain]
    simp [widths]
  | more plain _ ih =>
    rw [List.map_append,skipped plain]
    simp [widths,ih]

theorem Input.widths (h : Input source rows) :
    rows.toList.map String.length = (source.splitOn "\n").map String.length := by
  obtain ⟨spans,visible,_,render,lines⟩ := h
  have old := (splitOn_iff source '\n').mp rfl
  rw [counted lines,render.breaks,←counted old]
  rfl

theorem widths_agree (source : String) :
    (templateRows source).1.toList.map String.length = (source.splitOn "\n").map String.length :=
  (rows_iff.mp rfl).widths

end ViveProofs.CoreSyntax.Comments
