-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Named.Arguments
import ViveProofs.Parser.Family.Named.Signature
import Vive.Surface.Frame.Family.Named
import ViveProofs.Parser.Family.Header
import ViveProofs.Parser.Layout.Static.BindingResult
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

private theorem series_progress {item : Parse α} {more} (entry : Ends item) (after : Ends more)
    (progress : ∀ {s x u t}, EndMarker s.tokens → Reads item s x u → Reads more u true t → remaining t < remaining s) :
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
    exact progress marker one sep

private theorem series {item : Parse α} {more} (entry : Ends item) (after : Ends more) (comma : Continues more) :
    Ends (Frame.Family.series item more) := by
  apply series_progress entry after
  intro s x u t marker one sep
  obtain ⟨word,rfl⟩ := comma sep
  let raw := (entry marker).start.span one
  let shrinks := (marker.next raw).smaller (by simp [word]) (Span.refl (s:=advance u))
  exact Nat.lt_of_lt_of_le shrinks raw.available

theorem comma_end (entry : Ends item) : Ends (Frame.Family.series item (accept ",")) := by
  apply series entry (fun _ => Total.After.accept ",")
  intro s t h
  simpa using h

private theorem name (joined) : Ends (Frame.Family.parameter joined) := by
  intro base _
  unfold Frame.Family.parameter
  resolve Total.After.expect

private theorem binderSeries {item : Parse String} (entry : Ends item)
    (step : ∀ {s x t}, Reads item s x t → Span s t ∧ s.pos < t.pos) (mark : Ends more)
    (go : ∀ {u t}, Reads more u true t → Span u t ∧ (token u).text ≠ "<eof>") :
    Ends (Frame.Family.series item more) := by
  apply series_progress entry mark
  intro s x u t marker one sep
  obtain ⟨span,lt⟩ := step one
  obtain ⟨tail,live⟩ := go sep
  have available := (marker.next span).smaller live (Span.refl (s:=advance u))
  refine Nat.lt_of_le_of_lt tail.available ?_
  unfold remaining at available ⊢
  rw [span.tokens] at available ⊢
  omega

theorem locals_end : Ends (Frame.Family.series Frame.DeclarationFamily.localName Frame.DeclarationFamily.moreLocals) := by
  have item : Ends Frame.DeclarationFamily.localName := by
    intro base term
    have key := name false term
    unfold Frame.DeclarationFamily.localName
    resolve key
  apply binderSeries item (fun h => (Declared.localName_iff.mp h).span)
  · intro base _; unfold Frame.DeclarationFamily.moreLocals; resolve Total.After.expect
  · intro u t h
    obtain ⟨live,_,mark⟩ := Declared.moreLocals_iff.mp h
    exact ⟨mark.span,live⟩

theorem parameters_end (tuple) (joined selection := false) : Ends (Frame.Family.parameters tuple joined selection) := by
  intro base term
  have mark : Ends (Frame.Family.moreNames tuple selection) := by
    intro base _; unfold Frame.Family.moreNames; resolve Total.After.expect
  have all := binderSeries (name joined) (fun h => (binder_iff.mp h).span) mark (by
    intro u t h
    have go := moreNames_iff.mp h
    exact ⟨go.span,go.live⟩) term
  unfold Frame.Family.parameters
  resolve Total.After.expect

private theorem formalList_end (kind) (argument : Ends (Frame.DeclarationFamily.textual true)) :
    Ends (Frame.DeclarationFamily.formals kind) := by
  intro base term
  have mark : Ends Frame.DeclarationFamily.moreParameters := by
    intro base _; unfold Frame.DeclarationFamily.moreParameters; resolve Total.After.expect
  have formal : Ends (Frame.DeclarationFamily.formal kind) := by
    intro base h
    have key := name false h
    have arg (marked : Bool) : After base (Frame.DeclarationFamily.input marked) := by
      cases marked
      · exact Total.After.pure _
      refine Total.After.bind take _ Total.After.take ?_
      intro t
      split <;> resolve key
    have text := argument h
    unfold Frame.DeclarationFamily.formal Frame.DeclarationFamily.formalInput Frame.DeclarationFamily.annotation
    resolve key, arg
  have look := mark term
  have fields (paren) : After base (Frame.DeclarationFamily.listFormals kind paren) := by
    have rest : Ends (Frame.Family.series (Frame.DeclarationFamily.formal kind) (Frame.DeclarationFamily.moreFormals paren)) := by
      cases paren
      · apply series_progress formal mark
        intro s x u t marker one sep
        obtain ⟨span,lt⟩ := (Declared.formal_iff.mp one).span
        obtain ⟨live,rfl⟩ := Declared.more_iff.mp sep
        simp [Declared.more] at live
        have available := (marker.next span).smaller live.2 (Span.refl (s:=advance u))
        unfold remaining at available ⊢
        rw [span.tokens] at available ⊢
        omega
      · exact comma_end formal
    have items := rest term
    unfold Frame.DeclarationFamily.listFormals
    resolve items
  unfold Frame.DeclarationFamily.formals
  resolve fields

private theorem qualified (symbol : String) (bare : Bool) : Ends (Frame.Family.qualified symbol bare) := by
  intro base term
  have indexed : Total.After base (Frame.Family.indices symbol bare) := by
    unfold Frame.Family.indices Frame.Family.nextIndex Frame.Family.index Frame.Family.indexKey Parser.fieldLabel
    have tail (n : String) := Total.After.referenceFields (base := base) term n
    have adv (n : String) : Advances (referenceFields n) := by
      intro s x t h
      obtain ⟨_,fields,_⟩ := referenceFields_iff.mp h
      exact fields.span
    resolve Total.After.repeatedEnd, tail, adv
  unfold Frame.Family.qualified
  resolve indexed, Total.After.referenceFields

private theorem value (bare := false) : Ends (Frame.Family.value bare) := by
  intro base term
  have label (n : String) := qualified n bare term
  unfold Frame.Family.value
  apply Total.After.bind _ _ Total.After.take
  intro t
  cases Vive.Core.ByteLiterals.decode t.text <;> resolve Total.After.referenceFields, label

private theorem grouped (left right) (entry : Ends item) (bare := false) :
    Ends (Frame.DeclarationFamily.grouped left right item bare) := by
  intro base term
  have scalar := value bare term
  have seq := comma_end entry term
  unfold Frame.DeclarationFamily.grouped
  resolve seq, scalar, Total.After.expect

private theorem rowValue : Ends Frame.Family.rowValue := by
  intro base term
  have scalar := value false term
  unfold Frame.Family.rowValue
  resolve scalar

private theorem argumentRow : Ends Frame.DeclarationFamily.argumentRow := by
  intro base term
  have more : Ends Frame.DeclarationFamily.moreCells := by
    intro base _; unfold Frame.DeclarationFamily.moreCells; resolve Total.After.expect
  have cells := series_progress rowValue more (by
    intro s x u t marker one next
    obtain ⟨live,rfl⟩ := moreCells_iff.mp next
    simp at live
    obtain ⟨span,lt⟩ := (rowValue_iff.mp one).span
    have upper := (marker.next span).smaller live.2 (Span.refl (s:=advance u))
    unfold remaining at upper ⊢
    rw [span.tokens] at upper ⊢
    omega) term
  have tuple := grouped "(" ")" rowValue false term
  unfold Frame.DeclarationFamily.argumentRow
  resolve cells, tuple

theorem argument_end (bare := false) : Ends (Frame.DeclarationFamily.argument bare) := by
  intro base term s earlier
  unfold Total.Preserves Frame.DeclarationFamily.argument
  simp only [bind,EStateM.bind,show (get : Parse Cursor) s = .ok s s from rfl]
  cases found : Frame.DeclarationFamily.composed? s.tokens s.pos with
  | none => exact grouped "[" "]" argumentRow bare term s earlier
  | some part =>
    rcases part with ⟨j,w⟩
    have moved : Span s {s with pos := j} := ⟨rfl,Nat.le_of_lt (composed found).progress⟩
    have fields := Total.After.referenceFields term w _ (earlier.trans moved)
    exact Total.Outcome.prepend moved fields

theorem valueSpan_end (bare) : Ends (Frame.DeclarationFamily.valueSpan bare) := by
  intro base term s earlier
  unfold Total.Preserves Frame.DeclarationFamily.valueSpan
  simp only [bind,EStateM.bind,show (get : Parse Cursor) s = .ok s s from rfl]
  split
  · simp only [EStateM.bind,peek_eq]
    exact Total.After.syntaxError (α:=Unit) (token s) "expected a fragment input" s earlier
  · exact (Declared.run s bare).span

theorem textual_end (bare) : Ends (Frame.DeclarationFamily.textual bare) := by
  intro base term
  have grouped := comma_end (valueSpan_end false) term
  have scalar := argument_end bare term
  unfold Frame.DeclarationFamily.textual
  resolve scalar

theorem formals_end (kind) : Ends (Frame.DeclarationFamily.formals kind) :=
  formalList_end kind (textual_end true)

theorem separated_end {parser : Parse α} (entry : Ends parser) (n : Nat) (out : Array α) (comma : Bool) : Ends (Frame.Family.cells parser n out comma) := by
  intro base term
  have one := entry term
  induction n generalizing out with
  | zero => rw [Frame.Family.cells]; exact Total.After.pure _
  | succ _ ih => rw [Frame.Family.cells]; resolve Total.After.expect

theorem cells_end {parser : Parse α} (entry : Ends parser) (n : Nat) (out : Array α) :
    Ends (Frame.Family.cells parser n out) := separated_end entry n out true

private theorem row (tuple) (arity) : Ends (Frame.Family.row tuple arity) := by
  intro base term
  have items := separated_end rowValue arity #[] tuple term
  unfold Frame.Family.row
  resolve Total.After.expect

private theorem separator (lines scalar) : Ends (Frame.Family.separator lines scalar) := by
  intro base _
  unfold Frame.Family.separator
  resolve Total.After.expect

private theorem contents (tuple arity lines) :
    Ends (Frame.Family.series (Frame.Family.row tuple arity) (Frame.Family.separator lines (!tuple && arity == 1))) := by
  apply series_progress (row tuple arity) (separator lines _)
  intro s x u t marker one h
  have sep := separator_iff.mp h
  unfold Separator at sep
  split at sep
  · cases sep.1
  · split at sep
    · rename_i plain
      simp at plain
      obtain ⟨span,lt⟩ := (row_iff.mp one).span (by omega)
      have upper := (marker.next span).smaller plain.2 (Span.refl (s:=advance u))
      rw [←sep.2]
      unfold remaining at upper ⊢
      rw [span.tokens] at upper ⊢
      omega
    · split at sep
      · cases sep.2.1
      · rw [←sep.2.2]
        let span := (row tuple arity marker).start.span one
        exact Nat.lt_of_lt_of_le ((marker.next span).smaller (by simp [sep.1]) (Span.refl (s:=advance u))) span.available

private theorem literal (arity) : Ends (Frame.Family.literal arity) := by
  intro base term
  have table (tuple lines) := contents tuple arity lines term
  unfold Frame.Family.literal
  resolve table

private theorem table (scope) (tuple) (arity) : Ends (Frame.Family.table scope tuple arity) := by
  intro base term
  have rows := literal arity term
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
      cases codes.boundRows n.text (tuple || arity > 1) arity <;> resolve Total.After.expect

private theorem rangeValue (codes) (s : Cursor) (size) : Total.Result s.path (Frame.Family.Range.value codes s size) := by
  unfold Frame.Family.Range.value
  exact (Layout.Static.atLineResult ..).bind (by rintro ⟨_,_⟩ _; trivial)

private theorem rangeEnd (scope part) : Ends (Frame.Family.rangeBound scope part) := by
  intro base _
  have plain : After base (Frame.Family.numericBound scope part) := by
    unfold Frame.Family.numericBound
    resolve Total.After.expect
  cases scope with
  | none => exact plain
  | some env =>
    intro s before
    unfold Total.Preserves Frame.Family.rangeBound
    simp only [bind,EStateM.bind,show (get : Parse Cursor) s = .ok s s from rfl]
    cases k : Frame.Family.Range.extra? s.tokens s.pos with
    | none => exact plain s before
    | some extra =>
      dsimp only
      cases hit : Frame.Family.Range.value env.codes s (extra+1) with
      | ok n => exact ⟨rfl,Nat.le_add_right _ _⟩
      | error msg => exact ⟨.refl,(rangeValue ..).failure hit⟩

private theorem selection (scope) (tuple) (arity) : Ends (Frame.Family.selection scope tuple arity) := by
  intro base term
  have prior := table scope tuple arity term
  have bound (part) : After base (Frame.Family.rangeBound scope part) := rangeEnd scope part term
  unfold Frame.Family.selection
  resolve bound

theorem ends (scope) (splice := false) : Ends (Frame.familyHeader scope splice) := by
  intro base term
  have params (tuple) := parameters_end tuple scope.isSome true term
  have index (tuple) : Total.After base (Frame.Family.index? tuple scope.isSome) := by
    have key := name scope.isSome term
    unfold Frame.Family.index?
    resolve key
  have bounds : Total.After base (Frame.Family.binders scope.isSome) := by
    unfold Frame.Family.binders
    resolve params, index
  have items (tuple) (n) := selection scope tuple n term
  unfold Frame.familyHeader Frame.Family.loopHead
  resolve bounds, items

end ViveProofs.Parser.Family
