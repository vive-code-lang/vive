-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Number
import ViveProofs.Parser.Path.Syntax
import ViveProofs.Grammar.Lexer.Classes

/-! A constant is a byte, number, or a possibly qualified symbol.
    Static rows can also contain individual infix operators.
    A dotted segment is a nonreserved identifier. At either end
    of a code reference any valid symbol spelling is allowed. -/
namespace ViveProofs.Parser.Family
open Vive.Surface (reserved validName)
open Grammar (Rule)
open Grammar.Rule (ref literal many optional)

namespace Form

private theorem name (valid : Schema g) (id : Vive.Identifier.valid (token s).text) : Syntax g word s (advance s) := by
  by_cases kw : reserved (token s).text
  · have form : Syntax g (ref "reserved-word") s (advance s) :=
      ⟨rfl,_,.next .nil,(valid.keywords.reserved_iff _).mpr kw⟩
    exact form.grant (valid.cells _ _ (by simp [values]))
  · have form : Syntax g ident s (advance s) := Syntax.ident (by simp [validName,id,kw])
    exact form.grant (valid.cells _ _ (by simp [values]))

private theorem label (id : Vive.Identifier.valid (token s).text) : Syntax g coreName s (advance s) :=
  Syntax.lexical ((Grammar.Lexical.core_name_iff _).mpr
    (.inl (Grammar.Lexer.name_hyphen ((Grammar.Lexical.name_iff _).mp id))))

private theorem labels (fields : DeclaredFields s xs t) :
    Syntax g (many (.seq (literal ".") coreName)) s t := by
  induction fields with
  | stop => exact .none
  | cons dot id _ ih => exact ((Syntax.literal dot).seq (label (Bool.and_eq_true_iff.mp id).1)).more ih

private theorem keySyntax (h : IndexKey s v t) (valid : Schema g) (src : Input s) : Syntax g indexKey s t := by
  simp only [IndexKey] at h
  split at h
  · obtain ⟨family,_,_,fields,selector,member,_,rfl⟩ := h
    have suffix := (Syntax.literal selector).seq (label (g:=g) member)
    have path := ((label family).seq (labels fields)).grant (valid.cells "place-path" catalogPath (by simp [values]))
    have book := path.grant (valid.cells "catalog-name" _ (by simp [values]))
    have label := book.seq (suffix.grant (valid.cells "code-selector" _ (by simp [values])))
    have full := label.grant (valid.cells "code-value" _ (by simp [values]))
    exact (full.grant (valid.cells "code-number" _ (by simp [values]))).right
  · obtain ⟨id | n,_,rfl⟩ := h
    · exact (name valid ((src.at_ rfl).name id)).left
    · have int : Syntax g (.token "INT") s (advance s) := Syntax.lexical n
      exact (int.grant (valid.cells "code-number" _ (by simp [values]))).right

private theorem indexSyntax (h : Index s v t) (valid : Schema g) (src : Input s) :
    ∃ u, Syntax g (optional (literal "@")) s u ∧ Syntax g indexKey u t := by
  unfold Index at h
  split at h
  · rename_i mark
    obtain ⟨_,k,_⟩ := h
    exact ⟨_,(Syntax.literal mark).present,keySyntax k valid src.advance⟩
  · exact ⟨_,.absent,keySyntax h valid src⟩

private theorem selections (h : Indices bare stem s v t) (valid : Schema g) (input : Input s) :
    Syntax g (many selection) s t := by
  induction h with
  | done last =>
    simp [IndexStep] at last
    obtain ⟨_,_,rfl⟩ := last
    exact .none
  | more next _ ih =>
    simp [IndexStep,OpenIndex] at next
    obtain ⟨⟨_,mark⟩,_,_,index,close,_,fields,_⟩ := next
    obtain ⟨_,address,pos⟩ := indexSyntax index valid input.advance
    have start := (input.advance.span index.span).advance
    exact ((Syntax.literal mark).seq (address.seq (pos.seq ((Syntax.literal close).seq
      (DeclaredFields.grammar fields))))).more (ih (start.span fields.span))

private theorem reference (valid : Schema g) (input : Input u) (stem : Syntax g symbol s u) (q : Qualified bare key u v t) :
    Syntax g (ref "family-symbol") s t := by
  unfold Qualified at q
  split at q
  next mark =>
    obtain ⟨member,_,fields,_⟩ := q
    have suffix := fields.grammar (g:=g)
    rcases member with star | id
    · have form := stem.seq ((Syntax.literal mark).seq ((Syntax.literal star).seq suffix))
      exact form.grant (valid.cells _ (qualified (literal "*")) (by simp [values]))
    · have form := stem.seq ((Syntax.literal mark).seq ((name valid id).seq suffix))
      exact form.grant (valid.cells _ (qualified word) (by simp [values]))
  next =>
    exact (stem.seq (selections q valid input)).grant (valid.cells _ _ (by simp [values]))

theorem value (valid : Schema g) (input : Input s) (h : Value s v t bare) : Syntax g cell s t := by
  have atom := input.at_ (t:=s) rfl
  simp only [Value] at h
  split at h
  · rw [←h.2.2]
    exact (Syntax.lexical (atom.bytes h.1)).grant (valid.cells _ _ (by simp [values]))
  split at h
  next id =>
    obtain ⟨xs,u,fields,member⟩ := h
    simp [Vive.Surface.Frame.Family.placeCell,atom.separate] at id
    have key := (name valid (atom.name (by simp [Vive.Surface.Frame.Family.indexSymbol,id]))).seq (DeclaredFields.grammar fields)
    exact (reference valid (input.advance.span fields.span) key member).grant (valid.cells _ _ (by simp [values]))
  next =>
    rw [←h.2.2]
    rcases atom.number h.1 with n | f
    · exact (Syntax.lexical n).grant (valid.cells _ _ (by simp [values]))
    · exact (Syntax.lexical f).grant (valid.cells _ _ (by simp [values]))

theorem rowValue (valid : Schema g) (src : Input s) (h : RowValue s v t) : Syntax g rowCell s t := by
  unfold RowValue at h
  split at h
  · rename_i first
    rw [←h.2]
    have atom := src.at_ (t:=s) rfl
    have form : Syntax g cell s (advance s) := by
      rcases atom.number (.inl (.inl first)) with n | f
      · exact (Syntax.lexical n).grant (valid.cells _ _ (by simp [values]))
      · exact (Syntax.lexical f).grant (valid.cells _ _ (by simp [values]))
    exact form.grant (valid.forms _ _ (by simp [named]))
  split at h
  · rename_i c found
    rw [←h.2.1]
    exact integerCell valid found h.2.2.1
  split at h
  · exact (value valid src h).grant (valid.forms _ _ (by simp [named]))
  · rename_i active
    rw [power_priority] at active
    rw [←h.2.2]
    have ops : Grammar.Supplies g ValueShapes.operators := fun n r mem => valid.forms n r (by simp [named,mem])
    have op : Syntax g (ref "infix-op") s (advance s) :=
      (Syntax.literal rfl).grant (ValueShapes.infix_grant ops (Nat.pos_of_ne_zero active))
    exact op.grant (valid.forms _ _ (by simp [named]))

private theorem later {P : Reading String}
    (render : ∀ {s w t}, Input s → P s w t → Syntax g rule s t)
    (step : ∀ {s w t}, P s w t → Span s t ∧ s.pos < t.pos)
    (input : Input s) (h : Entries P flag s xs t) (yes : flag = true) :
    Syntax g (many (.seq (literal ",") rule)) s t := by
  induction h with
  | nil => exact .none
  | cons mark x _ ih =>
    rw [yes] at mark
    obtain ⟨comma,rfl⟩ := mark
    exact ((Syntax.literal comma).seq (render input.advance x)).more (ih (input.advance.span (step x).1) rfl)

theorem filled (valid : Schema g) (input : Input s) (h : Cells false s xs t) (nonempty : xs ≠ []) :
    Syntax g (sequence rowCell) s t := by
  cases h with
  | nil => contradiction
  | cons mark x rest =>
    cases mark
    exact (rowValue valid input x).seq (later (rowValue valid) RowValue.span (input.span x.span.1) rest rfl)

private theorem tokenPart (valid : Schema g) (word_ : Declared.Part (token s).text) : Syntax g inputPart s (advance s) := by
  have h : Syntax g fragmentToken s (advance s) := by
    apply Syntax.lexical
    obtain ⟨last,first⟩ := word_
    unfold Vive.Surface.Frame.DeclarationFamily.partner? at first
    split at first <;> try contradiction
    simp_all [Grammar.Lexical.vocabulary,Grammar.Lexical.fragmentWord,Vive.Surface.Frame.DeclarationFamily.lastPart]
  exact h.grant (valid.forms _ _ (by simp [named]))

private theorem enclosed (valid : Schema g)
    (end_ : Vive.Surface.Frame.DeclarationFamily.partner? (token s).text = some (token u).text)
    (inside : Syntax g (many inputPart) (advance s) u) : Syntax g inputPart s (advance u) := by
  unfold Vive.Surface.Frame.DeclarationFamily.partner? at end_
  split at end_ <;> try contradiction
  all_goals
    rename_i left
    exact ((Syntax.literal left).seq (inside.seq (Syntax.literal (Option.some.inj end_).symm))).grant
      (valid.forms _ _ (by simp [named,brackets]))

private theorem trail (valid : Schema g) (h : Declared.Run s t) : Syntax g (many inputPart) s t := by
  induction h with
  | stop => exact .none
  | next word_ _ ih => exact (tokenPart valid word_).more ih
  | group pair _ _ a b => exact (enclosed valid pair a).more b

theorem inputRun (valid : Schema g) (run : Declared.Run s t) (moved : s.pos < t.pos) :
    Syntax g (ref "fragment-input") s t := by
  have items : Syntax g (adjacentItems inputPart) s t := by
    cases run with
    | stop => omega
    | next one rest => exact (tokenPart valid one).seq (trail valid rest)
    | group pair a b => exact (enclosed valid pair (trail valid a)).seq (trail valid b)
  exact items.grant (valid.forms _ _ (by simp [named]))

private theorem captured (valid : Schema g) (h : Declared.Capture b s t) : Syntax g (ref "fragment-input") s t :=
  inputRun valid h.run h.progress.2

theorem textual (valid : Schema g) (read : Declared.Textual s text t) : Syntax g actual s t := by
  unfold Declared.Textual at read
  split at read
  · rename_i left
    obtain ⟨u,inner,right,rfl,_⟩ := read
    have pair := enclosed valid (s:=s) (u:=u)
      (by simp [left,right,Vive.Surface.Frame.DeclarationFamily.partner?]) (trail valid inner.run)
    have item : Syntax g (ref "fragment-input") s (advance u) :=
      (pair.seq (Syntax.none (a:=inputPart))).grant (valid.forms _ _ (by simp [named,adjacentItems]))
    exact item.grant (valid.forms _ _ (by simp [named]))
  · exact (captured valid read.1).grant (valid.forms _ _ (by simp [named]))

private theorem argument (valid : Schema g)
    (h : Declared.Selected f bare s x t) : Syntax g actual s t := by
  have read := h.1
  unfold Declared.Spelling at read
  split at read
  · exact (captured valid read.1).grant (valid.forms _ _ (by simp [named]))
  · exact textual valid read

private theorem extra (valid : Schema g)
    (xs : Declared.Chosen true flag params s vs t) (yes : flag = true) :
    Syntax g (many (.seq (literal ",") actual)) s t := by
  induction xs with
  | nil => exact .none
  | cons mark v _ ih =>
    rw [yes] at mark
    obtain ⟨sym,rfl⟩ := mark
    exact ((Syntax.literal sym).seq (argument valid v)).more (ih rfl)

theorem actuals (valid : Schema g) (h : Declared.Chosen true false fs s xs t) :
    Syntax g (optional (sequence actual)) s t := by
  cases h with
  | nil => exact .absent
  | cons mark x rest =>
    cases mark
    exact ((argument valid x).seq (extra valid rest rfl)).present

private theorem plainCells (valid : Schema g) (h : Declared.Chosen false flag fs s xs t)
    (no : flag = false) : Syntax g (many actual) s t := by
  induction h with
  | nil => exact .none
  | cons mark x _ ih =>
    rw [no] at mark
    cases mark
    exact (argument valid x).more (ih rfl)

theorem plain_actuals (valid : Schema g) (h : Declared.Chosen false false fs s xs t) :
    Syntax g (many actual) s t := plainCells valid h rfl

end Form

end ViveProofs.Parser.Family
