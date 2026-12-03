-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Substitution.Scanning

/-! VC-018. Compare the sparse column map produced by the compiler
    with the template's literal and substituted spans in source order. -/
namespace ViveProofs.Diagnostics.Substitution
open Vive.Surface.Frame Vive.Surface.Frame.Substitution ViveProofs.Text

/-- Within a literal, point to the same character. Within an inserted
    value, point to the token that named it. -/
def sourceOffset : List Segment → Nat → Nat
  | [],i => i
  | h::t,i =>
    if i < h.output.length then if h.value?.isSome then 0 else i
    else h.original.length + sourceOffset t (i-h.output.length)

theorem inside (before : List Segment) (seg : Segment) (after : List Segment) (pos : Nat)
    (inSpan : pos < seg.output.length) :
    sourceOffset (before ++ seg::after) ((before.flatMap Segment.output).length + pos) =
      (before.flatMap Segment.original).length + (if seg.value?.isSome then 0 else pos) := by
  induction before with
  | nil => simp [sourceOffset,inSpan]
  | cons s rest ih =>
    simp only [List.cons_append,List.flatMap_cons,List.length_append,Nat.add_assoc,sourceOffset]
    rw [if_neg (by omega),Nat.add_sub_cancel_left,ih]

theorem after (xs : List Segment) (i : Nat) :
    sourceOffset xs ((xs.flatMap Segment.output).length + i) = (xs.flatMap Segment.original).length + i := by
  induction xs with
  | nil => simp [sourceOffset]
  | cons h t ih =>
    simp only [List.flatMap_cons,List.length_append,Nat.add_assoc,sourceOffset]
    rw [if_neg (by omega),Nat.add_sub_cancel_left,ih]

private def offset (site : RowOrigin) (n : Nat) :=
  site.changes.foldl (fun pos edit => edit.original pos) n

private def adjusted (parts : List Segment) (used at_ : Nat) :=
  if at_ < used then at_ else used + sourceOffset parts (at_-used)

@[simp] private theorem lengthString (text : String) : text.length = text.data.length := rfl

@[simp] private theorem data_append (x y : String) : (x ++ y).data = x.data ++ y.data := rfl

private theorem emit_span (out : ExpandedRow) (h : Segment) (t : List Segment) (i : Nat) :
    offset (emit out h).origin (adjusted t (emit out h).text.length i) =
      offset out.origin (adjusted (h::t) out.text.length i) := by
  cases hv : h.value? with
  | none =>
    simp [emit,hv,append,adjusted,sourceOffset,Segment.output,Nat.sub_sub]
    congr 1
    split <;> split <;> (try split) <;> omega
  | some val =>
    simp only [emit,hv,ExpandedRow.replace,offset,List.foldl_cons]
    congr 1
    simp [Replacement.original,adjusted,sourceOffset,Segment.output,hv,Nat.sub_sub]
    repeat' first | omega | split

private theorem fold_offset (parts : List Segment) (out : ExpandedRow) (i : Nat) :
    offset (parts.foldl emit out).origin i = offset out.origin (adjusted parts out.text.length i) := by
  induction parts generalizing out with
  | nil =>
    simp only [adjusted,sourceOffset,List.foldl_nil]
    congr 1
    split <;> omega
  | cons h t ih => rw [List.foldl_cons,ih,emit_span]

private theorem emit_text (out : ExpandedRow) (seg : Segment) :
    (emit out seg).text.data = out.text.data ++ seg.output := by
  cases hv : seg.value? <;> simp [emit,hv,append,ExpandedRow.replace,Segment.output]

theorem fold_text (parts : List Segment) (out : ExpandedRow) :
    (parts.foldl emit out).text.data = out.text.data ++ parts.flatMap Segment.output := by
  induction parts generalizing out with
  | nil => simp
  | cons s ss ih => simp [ih,emit_text]

def rendered (env : Bindings) (xs : List Char) := (parts env xs).flatMap Segment.output

theorem text_eq (row : String) (env) : text row env = String.mk (rendered env row.toList) := by
  unfold text
  rw [scan_eq]
  apply String.ext
  exact fold_text _ _

theorem fold_file (parts : List Segment) (out : ExpandedRow) :
    (parts.foldl emit out).origin.file = out.origin.file ∧
      (parts.foldl emit out).origin.number = out.origin.number := by
  induction parts generalizing out with
  | nil => simp
  | cons s ss ih => simp only [List.foldl_cons,(ih _).1,(ih _).2]; cases hv : s.value? <;> simp [emit,hv,append,ExpandedRow.replace]

theorem fold_column (parts : List Segment) (site : RowOrigin) (i : Nat) :
    (parts.foldl emit ⟨"",site⟩).origin.column (i+1) = site.column (sourceOffset parts i + 1) := by
  unfold RowOrigin.column
  simp only [Nat.add_sub_cancel]
  change offset _ i + 1 = offset site _ + 1
  simp [fold_offset,adjusted]

end ViveProofs.Diagnostics.Substitution
