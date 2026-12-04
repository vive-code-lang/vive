-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Header
import ViveProofs.Parser.Total.Loops

/-! Family list readers make progress on the comma separating two
    items. The last token suffices for termination, even on a stream
    containing earlier marker spellings introduced by substitution. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Total (After)
open scoped Total Pass.Recursion

abbrev Ends (p : Parse α) := ∀ {base : Cursor}, EndMarker base.tokens → After base p

private def Continues (more : Parse Bool) :=
  ∀ {s t}, Reads more s true t → (token s).text = "," ∧ advance s = t

private theorem series {item : Parse α} {more} (entry : Ends item) (after : Ends more) (comma : Continues more) :
    Ends (Frame.Family.series item more) := by
  intro base term
  rw [series_loop]
  refine Total.After.loop _ _ ?_ ?_ term
  · intro out
    have first := entry term
    have last := after term
    unfold iteration
    resolve Total.After.expect
  · intro out s a t marker h
    obtain ⟨x,u,one,sep,_⟩ := iteration_more.mp h
    obtain ⟨word,rfl⟩ := comma sep
    have raw := (entry marker).start.span one
    have shrinks := (marker.next raw).smaller (by simp [word]) (Span.refl (s:=advance u))
    exact Nat.lt_of_lt_of_le shrinks raw.available

private theorem name : Ends (do return (← identifier).text) := by
  intro base _
  resolve Total.After.expect

theorem parameters_end (tuple) : Ends (Frame.Family.parameters tuple) := by
  intro base term
  let more := if tuple then accept "," else pure false
  have mark : Ends more := by intro base _; unfold more; resolve Total.After.expect
  have comma : Continues more := by intro s t h; cases tuple <;> simp [more] at h; exact h
  have all := series name mark comma term
  unfold more at all
  unfold Frame.Family.parameters
  resolve Total.After.expect

private theorem qualified (symbol : String) : Ends (Frame.Family.qualified symbol) := by
  intro base term
  have indexed : Total.After base (Frame.Family.indices symbol) := by
    unfold Frame.Family.indices
    have tail (n : String) := Total.After.referenceFields (base := base) term n
    have adv (n : String) : Advances (referenceFields n) := by
      intro s x t h
      obtain ⟨_,fields,_⟩ := referenceFields_iff.mp h
      exact fields.span
    resolve Total.After.repeatedEnd, tail, adv
  unfold Frame.Family.qualified
  resolve indexed

private theorem value : Ends Frame.Family.value := by
  intro base term
  have label (n : String) := qualified n term
  unfold Frame.Family.value
  apply Total.After.bind _ _ Total.After.take
  intro t
  cases Vive.Core.ByteLiterals.decode t.text <;> resolve Total.After.referenceFields, label

theorem cells_end (n : Nat) (out : Array String) : Ends (Frame.Family.cells n out) := by
  intro base term
  have one := value term
  induction n generalizing out with
  | zero => rw [Frame.Family.cells]; exact Total.After.pure _
  | succ _ ih => rw [Frame.Family.cells]; resolve Total.After.expect

private theorem row (tuple) (arity) : Ends (Frame.Family.row tuple arity) := by
  intro base term
  have items := cells_end arity #[] term
  unfold Frame.Family.row
  resolve Total.After.expect

private theorem separator (lines) : Ends (Frame.Family.separator lines) := by
  intro base _
  unfold Frame.Family.separator
  resolve Total.After.expect

private theorem comma (lines) : Continues (Frame.Family.separator lines) := by
  intro s t h
  have sep := separator_iff.mp h
  unfold Separator at sep
  split at sep
  · cases sep.1
  · split at sep
    · cases sep.2.1
    · exact ⟨sep.1,sep.2.2⟩

private theorem literal (tuple) (arity) : Ends (Frame.Family.literal tuple arity) := by
  intro base term
  have table (lines) := series (row tuple arity) (separator lines) (comma lines) term
  unfold Frame.Family.literal
  resolve table

private theorem table (scope) (tuple) (arity) : Ends (Frame.Family.table scope tuple arity) := by
  intro base term
  have rows := literal tuple arity term
  unfold Frame.Family.table
  cases scope with
  | none => exact rows
  | some codes =>
    apply Total.After.bind _ _ Total.After.peek
    intro first
    split
    · resolve Total.After.expect
    · apply Total.After.bind _ _ Total.After.identifier
      intro n
      cases codes.group? n.text with
      | none => resolve Total.After.expect
      | some rows =>
        cases hit : Frame.CodeColumns.bindings codes rows arity <;> simp only [hit] <;> resolve Total.After.expect

theorem ends (scope) : Ends (Frame.familyHeader scope) := by
  intro base term
  have params (tuple) := parameters_end tuple term
  have items (tuple) (n) := table scope tuple n term
  unfold Frame.familyHeader
  resolve params, items

end ViveProofs.Parser.Family
