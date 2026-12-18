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
  unfold Frame.Family.parameter readName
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

theorem locals_end : Ends (Frame.Family.series (Frame.Family.parameter false) Frame.DeclarationFamily.moreLocals) := by
  apply binderSeries (name false) (fun h => (binder_iff.mp h).span)
  · intro base _; unfold Frame.DeclarationFamily.moreLocals; resolve Total.After.expect
  · intro u t h
    obtain ⟨live,_,mark⟩ := Declared.moreLocals_iff.mp h
    exact ⟨mark.span,live⟩

theorem parameters_end (tuple joined) (index? : Option String) :
    Ends (Frame.Family.parameters tuple joined index?) := by
  intro base term
  have mark : Ends (Frame.Family.moreNames tuple) := by
    intro base _; unfold Frame.Family.moreNames; resolve Total.After.expect
  have all := binderSeries (name joined) (fun h => (binder_iff.mp h).span) mark (by
    intro u t h
    have go := moreNames_iff.mp h
    exact ⟨go.span,go.live⟩) term
  unfold Frame.Family.parameters
  resolve Total.After.expect

private theorem typeRead_end : After base Frame.DeclarationFamily.typedInput := by
  intro s earlier
  unfold Total.Preserves Frame.DeclarationFamily.typedInput
  simp only [bind,EStateM.bind,show (get : Parse Cursor) s = .ok s s from rfl]
  cases got : Frame.DeclarationFamily.inputType? s with
  | none =>
    simp only [EStateM.bind,peek_eq]
    exact Total.After.syntaxError (α:=Frame.TemplateType) (token s) "expected a fragment input type" s earlier
  | some pair =>
    obtain ⟨v,n⟩ := pair
    cases issue : Parser.typeHyphen? s (s.pos+n) v.val
    · simp only [issue]
      exact ⟨rfl, Nat.le_add_right _ _⟩
    · simp only [issue]
      exact Total.After.syntaxError (α:=Frame.TemplateType) _ _ s earlier

private theorem formalList_end (kind) (argument : Ends Frame.DeclarationFamily.textual) :
    Ends (Frame.DeclarationFamily.formals kind fragment) := by
  intro base term
  have mark : Ends (Frame.DeclarationFamily.moreParameters fragment) := by
    intro base _; unfold Frame.DeclarationFamily.moreParameters; resolve Total.After.expect
  have formal : Ends (Frame.DeclarationFamily.formal kind) := by
    intro base h
    have key := name false h
    have arg (chosen : Option Frame.TemplateInput) : After base (Frame.DeclarationFamily.formalInput chosen) := by
      unfold Frame.DeclarationFamily.formalInput
      cases chosen with
      | some _ => exact Total.After.pure _
      | none =>
        simp only [pure_bind]
        refine Total.After.bind _ _ (Total.After.accept ":") ?_
        intro yes
        split
        · exact Total.After.bind _ _ typeRead_end (fun _ => Total.After.pure _)
        · exact Total.After.pure _
    have text := argument h
    unfold Frame.DeclarationFamily.formal Frame.DeclarationFamily.mode Frame.DeclarationFamily.fallback
    resolve key, arg
  have look := mark term
  have fields (paren) : After base (Frame.DeclarationFamily.listFormals kind fragment paren) := by
    have rest : Ends (Frame.Family.series (Frame.DeclarationFamily.formal kind) (Frame.DeclarationFamily.moreFormals fragment paren)) := by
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

private theorem fieldsEnd (term : EndMarker base.tokens) (n : String) : After base (Frame.Family.cellFields n) := by
  unfold Frame.Family.cellFields dottedFields Frame.Family.cellLabel readName
  simp only [map_eq_pure_bind]
  resolve Total.After.repeatedEnd

private theorem opened : After base Frame.Family.opened := by
  unfold Frame.Family.opened
  resolve Total.After.expect

private theorem move (n : Nat) : After base (modify fun (c : Cursor) => {c with pos := c.pos+n+1}) := by
  intro s _
  exact ⟨rfl,by dsimp; omega⟩

private theorem qualified (root : Token) (symbol : String) (bare : Bool) : Ends (Frame.Family.qualified root symbol bare) := by
  intro base term
  have indexed (path : String) : Total.After base (Frame.Family.indices path bare) := by
    unfold Frame.Family.indices Frame.Family.nextIndex Frame.Family.index
    have tail (n : String) := fieldsEnd (base := base) term n
    have adv (n : String) : Advances (Frame.Family.cellFields n) := by
      intro s x t h
      obtain ⟨_,fields,_⟩ := cellFields_iff.mp h
      exact fields.span
    have key : After base Frame.Family.indexValue := by
      unfold Frame.Family.indexValue
      apply Total.After.bind _ _ Total.After.get
      intro s
      cases Frame.Family.indexNumber? s <;> simp only
      · unfold Frame.Family.indexKey Frame.Family.memberKey
        resolve tail
      · resolve move
    have keySpan : Advances Frame.Family.indexValue := fun _ _ _ h => (indexValue_iff.mp h).span
    resolve Total.After.repeatedEnd, tail, adv, key, keySpan
  unfold Frame.Family.qualified Frame.Family.memberKey
  resolve indexed, fieldsEnd, opened

private theorem value (bare := false) : Ends (Frame.Family.value bare) := by
  intro base term
  have label (root : Token) (n : String) := qualified root n bare term
  unfold Frame.Family.value
  apply Total.After.bind _ _ Total.After.take
  intro t
  cases Vive.Core.ByteLiterals.measure t.text <;> resolve fieldsEnd, label

private theorem rowValue : Ends Frame.Family.rowValue := by
  intro base term
  have scalar := value false term
  unfold Frame.Family.rowValue
  apply Total.After.bind _ _ Total.After.get
  intro s
  dsimp only
  split
  · resolve Total.After.take
  split
  · cases Vive.Core.ByteLiterals.decodePacked s.tokenAt.text <;> resolve Total.After.take
  cases Frame.Family.numberCell? s <;> simp only <;> resolve scalar, move

theorem valueSpan_end (bare) (text := false) : Ends (Frame.DeclarationFamily.valueSpan bare text) := by
  intro base term s earlier
  unfold Total.Preserves Frame.DeclarationFamily.valueSpan
  simp only [bind,EStateM.bind,show (get : Parse Cursor) s = .ok s s from rfl]
  split
  · simp only [EStateM.bind,peek_eq]
    exact Total.After.syntaxError (α:=Unit) (token s) "expected a fragment input" s earlier
  · exact (Declared.run s bare text).span

theorem textual_end : Ends Frame.DeclarationFamily.textual := by
  intro base term
  have grouped := comma_end (valueSpan_end false) term
  have scalar := valueSpan_end true true term
  unfold Frame.DeclarationFamily.textual
  repeat' first
    | exact Total.After.pure _
    | exact Total.After.syntaxError _ _
    | refine Total.After.bind _ _ (by resolve scalar) ?_; intro _
    | dsimp only; split

theorem formals_end (kind fragment) : Ends (Frame.DeclarationFamily.formals kind fragment) :=
  formalList_end kind textual_end

theorem separated_end {parser : Parse α} (entry : Ends parser) (n : Nat) (out : Array α) (comma : Bool) : Ends (Frame.Family.cells parser n out comma) := by
  intro base term
  have one := entry term
  induction n generalizing out with
  | zero => rw [Frame.Family.cells]; exact Total.After.pure _
  | succ _ ih => rw [Frame.Family.cells]; resolve Total.After.expect

theorem cells_end {parser : Parse α} (entry : Ends parser) (n : Nat) (out : Array α) :
    Ends (Frame.Family.cells parser n out) := separated_end entry n out true

private theorem row (entry : Ends parser) (tuple) (arity) : Ends (Frame.Family.readRow parser tuple arity) := by
  intro base term
  have items := separated_end entry arity #[] tuple term
  unfold Frame.Family.readRow
  resolve Total.After.expect

private theorem separator (lines scalar) : Ends (Frame.Family.separator lines scalar) := by
  intro base _
  unfold Frame.Family.separator
  resolve Total.After.expect

private theorem contents (entry : Ends parser) (tuple arity lines)
    (progress : ∀ {s x t}, Reads (Frame.Family.readRow parser tuple arity) s x t → 0 < arity → Span s t ∧ s.pos < t.pos) :
    Ends (Frame.Family.series (Frame.Family.readRow parser tuple arity) (Frame.Family.separator lines (!tuple && arity == 1))) := by
  apply series_progress (row entry tuple arity) (separator lines _)
  intro s x u t marker one h
  have sep := separator_iff.mp h
  unfold Separator at sep
  split at sep
  · cases sep.1
  · split at sep
    · rename_i plain
      simp at plain
      obtain ⟨span,lt⟩ := progress one (by omega)
      have upper := (marker.next span).smaller plain.2 (Span.refl (s:=advance u))
      rw [←sep.2]
      unfold remaining at upper ⊢
      rw [span.tokens] at upper ⊢
      omega
    · split at sep
      · cases sep.2.1
      · rw [←sep.2.2]
        let span := (row entry tuple arity marker).start.span one
        exact Nat.lt_of_lt_of_le ((marker.next span).smaller (by simp [sep.1]) (Span.refl (s:=advance u))) span.available

private theorem readLiteral (entry : Ends parser) (arity)
    (progress : ∀ {tuple s x t}, Reads (Frame.Family.readRow parser tuple arity) s x t → 0 < arity → Span s t ∧ s.pos < t.pos) :
    Ends (Frame.Family.readLiteral parser arity) := by
  intro base term
  have table (tuple lines) := contents entry tuple arity lines progress term
  unfold Frame.Family.readLiteral
  resolve table

private theorem literal (arity) : Ends (Frame.Family.literal arity) :=
  readLiteral rowValue arity fun one => (row_iff.mp one).span

private theorem located (arity) : Ends (Frame.Family.readLiteral Frame.Family.locatedValue arity) := by
  have value : Ends Frame.Family.locatedValue := by
    intro base term
    have item := rowValue term
    unfold Frame.Family.locatedValue
    resolve item
  intro base term
  exact readLiteral value arity (fun one => ((readRow_iff locatedValue_iff).mp one).values.span) term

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
    · have name : After base (Frame.Family.rowPath first) := by
        unfold Frame.Family.rowPath
        split
        · exact Total.After.take
        · exact Total.After.reference term
      apply Total.After.bind _ _ name
      intro n
      apply Total.After.bind _ _ opened
      intro product
      cases (codes.atSite n.toSite).boundRows n.text (tuple || arity > 1) arity product <;> resolve Total.After.expect

private theorem rangeValue (codes) (s : Cursor) (size) : Total.Result s.path (Frame.Family.Range.value codes s size) := by
  unfold Frame.Family.Range.value
  let visible := fun (i : Nat) => s.tokens[i]?.any (·.text != "<eof>")
  let stop := Frame.Logical.Calls.through (s.pos+size) visible s.pos
  have span : Layout.Calls.Run (s.pos+size) visible s.pos stop :=
    (Layout.Calls.through_iff (Nat.le_add_right ..)).mp rfl
  have words : Layout.Static.Plain (s.tokens.extract s.pos stop) := by
    intro i live
    rw [Array.getElem_extract]
    simp only [Array.size_extract] at live
    have ok := span.accepts (s.pos+i) (by omega) (by omega)
    simpa [visible,Array.getElem?_eq_getElem (by omega : s.pos+i < s.tokens.size)] using ok
  apply (Layout.Static.namedResult _ _ _ words).bind
  intro n _
  split <;> first | trivial | exact Total.Result.syntaxError _ _

private theorem rangeEnd (scope part extra?) : Ends (Frame.Family.rangeBound scope part extra?) := by
  intro base _
  have plain : After base (Frame.Family.numericBound scope part) := by
    unfold Frame.Family.numericBound
    resolve Total.After.expect
  cases scope with
  | none => exact plain
  | some env =>
    cases extra? with
    | none => exact plain
    | some extra =>
      intro s before
      unfold Total.Preserves Frame.Family.rangeBound
      simp only [bind,EStateM.bind,show (get : Parse Cursor) s = .ok s s from rfl]
      cases hit : Frame.Family.Range.value env.constants s (extra+1) with
      | ok n => exact ⟨rfl,Nat.le_add_right _ _⟩
      | error msg => exact ⟨.refl,(rangeValue ..).failure hit⟩

private theorem selection (scope) (tuple) (arity) : Ends (Frame.Family.selection scope tuple arity) := by
  intro base term
  have prior := table scope tuple arity term
  have bound (part extra) : After base (Frame.Family.rangeBound scope part extra) := rangeEnd scope part extra term
  unfold Frame.Family.selection Frame.Family.rangeOr
  resolve bound

theorem ends (scope) (splice := false) : Ends (Frame.familyHeader scope splice) := by
  intro base term
  have params (tuple) (index) := parameters_end tuple scope.isSome index term
  have index (tuple) : Total.After base (Frame.Family.index? tuple scope.isSome) := by
    have key := name scope.isSome term
    unfold Frame.Family.index?
    resolve key
  have bounds : Total.After base (Frame.Family.binders scope.isSome) := by
    unfold Frame.Family.binders
    resolve params, index
  have items (tuple) (n) := selection scope tuple n term
  have sites (n) := located n term
  unfold Frame.familyHeader Frame.Family.loopHead Frame.Family.Binders.select
  resolve bounds, items, sites

end ViveProofs.Parser.Family
