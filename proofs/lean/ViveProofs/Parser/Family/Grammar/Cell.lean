-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Number
import ViveProofs.Parser.Path.Syntax
import ViveProofs.Grammar.Lexer.Spellings

/-! A constant is a byte, number, or a possibly qualified symbol.
    A dotted path or member selection preserves protected names. -/
namespace ViveProofs.Parser.Family
open Grammar (Rule)
open Grammar.Lexical (vocabulary)
open Grammar.Rule (ref literal many optional)

namespace Form

private theorem label (input : Input s) (id : Vive.Surface.Frame.placeWord (token s).text) :
    Syntax g coreName s (advance s) :=
  Syntax.lexical ((input.at_ rfl).name (by simp [Vive.Surface.Frame.Family.placeCell,id]))

private theorem labels (fields : CellFields s xs t) (input : Input s) :
    Syntax g (many (.seq (literal ".") coreName)) s t := by
  induction fields with
  | stop => exact .none
  | cons dot id _ ih => exact ((Syntax.literal dot).seq (label input.advance id)).more (ih input.advance.advance)

private theorem memberSyntax (valid : Schema g) (src : Input s) (mark : (token s).text = "::")
    (q : MemberKey stem (advance s) v t) :
    Syntax g (ref "code-selector") s t := by
  obtain ⟨member,_,fields,_⟩ := q
  have suffix := labels (g:=g) fields src.advance.advance
  rcases member with star | id
  · exact ((Syntax.literal mark).seq ((Syntax.literal star).seq suffix)).grant
      (valid.cells _ (selector (literal "*")) (by simp [values]))
  · exact ((Syntax.literal mark).seq ((label src.advance id).seq suffix)).grant
      (valid.cells _ (selector coreName) (by simp [values]))

private theorem keySyntax (h : IndexKey s v t) (valid : Schema g) (src : Input s) : Syntax g indexKey s t := by
  simp only [IndexKey] at h
  split at h
  · rename_i supplied
    exact ((src.at_ rfl).separate supplied.2.2).elim
  split at h
  · obtain ⟨family,_,next,fields,mark,member⟩ := h
    have suffix := memberSyntax valid (src.advance.span fields.span) mark member
    have head : Syntax g coreName s (advance s) := Syntax.lexical ((src.at_ rfl).name family)
    have path := (head.seq (labels fields src.advance)).grant (valid.cells "place-path" catalogPath (by simp [values]))
    have book := path.grant (valid.cells "catalog-name" _ (by simp [values]))
    have label := book.seq suffix
    have full := label.grant (valid.cells "code-value" _ (by simp [values]))
    exact (full.grant (valid.cells "code-number" _ (by simp [values]))).right
  · obtain ⟨id | n,_,rfl⟩ := h
    · exact (Syntax.lexical ((src.at_ rfl).name id)).left
    · have int : Syntax g (.token "INT") s (advance s) := Syntax.lexical n
      exact (int.grant (valid.cells "code-number" _ (by simp [values]))).right

/-- In source a closing parenthesis is its own token. -/
private theorem writtenIndex (src : Input s) (read : Vive.Surface.Frame.Family.indexNumber? s = some n) :
    Vive.Surface.Frame.Family.numberCell? s = some n := by
  have here : s.tokenAt = token s := rfl
  simp only [Vive.Surface.Frame.Family.indexNumber?,here] at read
  split at read
  · rename_i close
    obtain ⟨x,fit,_⟩ := Option.map_eq_some.mp read
    have mark := eq_of_beq close
    have num : NumberOrGroup (token s).text := .inr (.inr ⟨mark,.inr ⟨x,(primitive_iff ..).mp fit⟩⟩)
    have bare : Grammar.Lexer.BareWord (token s).text := by
      rcases (src.at_ rfl).number num with int | fp
      · exact Grammar.Lexer.numeral_bare ((Grammar.Lexical.int_iff _).mp int)
      · exact Grammar.Lexer.float_bare ((Grammar.Lexical.float_iff _).mp fp)
    rw [Text.lastChar,List.getLast?_eq_getLast bare.1] at mark
    have legal := bare.2 _ (List.getLast_mem bare.1)
    rw [show (token s).text.toList.getLast bare.1 = ')' from mark] at legal
    exact ((by decide : ¬ Grammar.Lexer.WordChar ')') legal).elim
  · exact read

private theorem coordinateSyntax (h : IndexValue s v t) (valid : Schema g) (src : Input s) : Syntax g coordinate s t := by
  unfold IndexValue at h
  split at h
  next n read =>
    obtain ⟨bare,fit,_,_,rfl⟩ := h
    have value := integerSyntax valid (writtenIndex src read) ((admits_iff _ _).mp fit)
    simp only [if_neg bare] at value
    exact value.left
  next => exact (keySyntax h valid src).right

private theorem indexSyntax (h : Index s v t) (valid : Schema g) (src : Input s) :
    ∃ u, Syntax g (optional (literal "@")) s u ∧ Syntax g coordinate u t := by
  unfold Index at h
  split at h
  · rename_i mark
    obtain ⟨_,k,_⟩ := h
    exact ⟨_,(Syntax.literal mark).present,coordinateSyntax k valid src.advance⟩
  · exact ⟨_,.absent,coordinateSyntax h valid src⟩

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
      (labels fields start))))).more (ih (start.span fields.span))

theorem fieldsSyntax (h : Opened s true t) : Syntax g opening s t := by
  obtain ⟨left,dots,right,rfl⟩ := h
  exact (Syntax.literal left).seq ((Syntax.literal dots).seq (Syntax.literal right))

private theorem reference (valid : Schema g) (input : Input u) (stem : Syntax g catalogPath s u) (q : Qualified root bare key u v t) :
    Syntax g (ref "family-symbol") s t := by
  unfold Qualified at q
  split at q
  next mark =>
    obtain ⟨_,_,member,path⟩ := q
    have body := selections path valid (input.advance.span member.span)
    have part := memberSyntax valid input mark member
    exact (stem.seq (part.seq body)).grant (valid.cells _ qualified (by simp [values]))
  next =>
    rcases q with ⟨mark,_⟩ | ⟨_,_,path,_⟩
    · exact (stem.seq (fieldsSyntax mark)).grant (valid.cells _ _ (by simp [values]))
    · exact (stem.seq (selections path valid input)).grant (valid.cells _ _ (by simp [values]))

theorem value (valid : Schema g) (input : Input s) (h : Value s v t bare) : Syntax g cell s t := by
  have atom := input.at_ (t:=s) rfl
  simp only [Value] at h
  split at h
  · rw [←h.2.2]
    have lit : vocabulary.token "BYTE-STRING" (token s) := h.1
    exact (Syntax.lexical lit).grant (valid.cells _ _ (by simp [values]))
  split at h
  next id =>
    obtain ⟨xs,u,fields,member⟩ := h
    simp [Vive.Surface.Frame.Family.placeCell,atom.separate] at id
    have key := (label (g:=g) input id).seq (labels fields input.advance)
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
      rcases atom.number (.inl first) with n | f
      · exact (Syntax.lexical n).grant (valid.cells _ _ (by simp [values]))
      · exact (Syntax.lexical f).grant (valid.cells _ _ (by simp [values]))
    exact form.grant (valid.forms _ _ (by simp [named]))
  split at h
  · rw [←h.2.2]
    have lit : vocabulary.token "BE-QUOTED-BYTES" (token s) := h.1
    exact (Syntax.lexical lit).grant (valid.forms _ _ (by simp [named]))
  split at h
  · rename_i c found
    rw [←h.2.1]
    exact integerCell valid found h.2.2.1
  exact (value valid src h).grant (valid.forms _ _ (by simp [named]))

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

private theorem captured (valid : Schema g) (h : Declared.Capture b s t typ) : Syntax g (ref "fragment-input") s t :=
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
  obtain ⟨_,read,_⟩ := h
  unfold Declared.Spelling at read
  split at read
  · exact (captured valid read.1).grant (valid.forms _ _ (by simp [named]))
  · exact textual valid read

private theorem extra (valid : Schema g)
    (xs : Declared.Chosen true flag n params s vs t) (yes : flag = true) :
    Syntax g (many (.seq (literal ",") actual)) s t := by
  induction xs with
  | nil | omitted => exact .none
  | cons _ mark v _ ih =>
    rw [yes] at mark
    obtain ⟨sym,rfl⟩ := mark
    exact ((Syntax.literal sym).seq (argument valid v)).more (ih rfl)

theorem actuals (valid : Schema g) (h : Declared.Chosen true false n fs s xs t) :
    Syntax g (optional (sequence actual)) s t := by
  cases h with
  | nil | omitted => exact .absent
  | cons _ mark x rest =>
    cases mark
    exact ((argument valid x).seq (extra valid rest rfl)).present

private theorem plainCells (valid : Schema g) (h : Declared.Chosen false flag n fs s xs t)
    (no : flag = false) : Syntax g (many actual) s t := by
  induction h with
  | nil | omitted => exact .none
  | cons _ mark x _ ih =>
    rw [no] at mark
    cases mark
    exact (argument valid x).more (ih rfl)

theorem plain_actuals (valid : Schema g) (h : Declared.Chosen false false n fs s xs t) :
    Syntax g (many actual) s t := plainCells valid h rfl

end Form

end ViveProofs.Parser.Family
