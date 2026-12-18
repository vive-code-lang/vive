-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Defaults
import ViveProofs.Parser.Family.Named.Source
import ViveProofs.Grammar.Lexer.Locations

/-! Family arguments preserve their token spelling, including
    quoted bytes. Tokens and reconstructed dotted paths exclude LF. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Vive.Surface

theorem lexical (scan : Vive.Surface.lex p src n = .ok ts) (mem : t ∈ ts.toList) :
    t.role = .ordinary := by
  obtain ⟨_,eq,valid⟩ := Grammar.Lexer.lex_located scan
  rw [eq] at mem
  rcases List.mem_append.mp mem with head | tail
  · obtain ⟨_,_,_,site⟩ := (valid _ head).source
    rw [site]
    rfl
  · rw [List.mem_singleton.mp tail]
    rfl

structure SingleToken (t : Token) : Prop where
  text : Single t.text
  place : Single t.placeKey.text
  /-- The spelling remains safe when a row changes the token text. -/
  member : ∀ s, Single s → Single ({t with text := s} : Token).operandName.text

theorem SingleToken.plain (role : t.role = .ordinary) (clean : Single t.text) : SingleToken t := by
  refine ⟨clean,by simpa [Token.placeKey,role] using clean,?_⟩
  simp [Token.operandName,role]

theorem SingleToken.rename (h : SingleToken t) {text : String} (clean : Single text) : SingleToken {t with text} := by
  refine ⟨clean,?_,h.member⟩
  have place := h.place
  unfold Token.placeKey at place ⊢
  split <;> simp_all

structure Stream (s : Cursor) : Prop where
  safe : ∀ {t : Cursor}, t.tokens = s.tokens → SingleToken (token t)

theorem Stream.here (h : Stream s) : Single (token s).text := (h.safe rfl).text

theorem Stream.place (h : Stream s) : Single (token s).placeKey.text := (h.safe rfl).place

theorem Stream.member (h : Stream s) : Single (token s).operandName.text :=
  (h.safe rfl).member _ h.here

theorem Stream.span (h : Stream s) (move : Span s t) : Stream t := ⟨fun eq => h.safe (eq.trans move.tokens)⟩

theorem Stream.advance (h : Stream s) : Stream (advance s) := h.span .advance

theorem stream (scan : Scanned path row n ts) : Stream {path,tokens:=ts} := by
  constructor
  intro s eq
  have same : s.tokens = ts := eq
  have at_ : token s ∈ ts.toList := by rw [←same]; exact Terminal.member (same.symm ▸ scan.terminal)
  apply SingleToken.plain (lexical (scanned_iff.mpr scan) at_)
  rcases Grammar.Lexer.lex_member (scanned_iff.mpr scan) at_ with eof | lex
  · rw [eof]; exact (by decide : Single "<eof>")
  · exact fun h => lex.line _ h rfl

private theorem dotted (fields : CellFields s xs t) (h : Stream s) (base_ : Single first) :
    Single (cellPath first xs) := by
  induction fields generalizing first with
  | stop => exact base_
  | cons _ _ _ ih => exact ih h.advance.advance ((base_.append (by decide : Single ".")).append h.advance.member)

private theorem memberWord (q : MemberKey stem s v t) (nm : Single stem) (h : Stream s) : Single v := by
  obtain ⟨_,_,fields,rfl⟩ := q
  exact dotted fields h.advance ((nm.append (by decide : Single "::")).append h.here)

private theorem key (q : IndexValue s v t) (h : Stream s) : Single v := by
  unfold IndexValue at q
  split at q
  · rw [←q.2.2.2.1]
    exact integer _
  simp only [IndexKey] at q
  split at q
  · obtain ⟨_,fields,rfl⟩ := q
    exact dotted fields h.advance h.here
  split at q
  · obtain ⟨_,_,_,fields,_,member⟩ := q
    exact memberWord member (dotted fields h.advance h.here) (h.advance.span fields.span).advance
  · rw [←q.2.1]; exact h.place

private theorem indexWord (q : Index s v t) (h : Stream s) : Single v := by
  unfold Index at q
  split at q
  · obtain ⟨_,name,rfl⟩ := q
    exact (show Single "@" by decide).append (key name h.advance)
  · exact key q h

private theorem selections (q : Indices bare stem s v t) (head : Single stem) (h : Stream s) : Single v := by
  induction q with
  | done last =>
    simp [IndexStep] at last
    rw [←last.2.1]; exact head
  | more next _ ih =>
    simp [IndexStep] at next
    obtain ⟨_,_,_,p,_,_,fields,rfl⟩ := next
    have index := ((head.append (by decide : Single "[")).append (indexWord p h.advance)).append (by decide : Single "]")
    have start := (h.advance.span p.span).advance
    exact ih (dotted fields start index) (start.span fields.span)

private theorem qualified (q : Qualified root bare stem s v t) (place : Single root.placeKey.text)
    (head : Single stem) (h : Stream s) : Single v := by
  unfold Qualified at q
  split at q
  · obtain ⟨_,_,member,path⟩ := q
    exact selections path (memberWord member head h.advance) (h.advance.span member.span)
  · rcases q with ⟨_,rfl⟩ | ⟨_,_,path,rfl⟩
    · exact head.append (by decide)
    have clean := selections path head h
    unfold Frame.Family.placePath
    split
    · rename_i key _formal role
      split
      · exact clean
      · have root_ : Single key := by simpa [Token.placeKey,role] using place
        exact root_.append (clean.drop _)
    · exact clean

theorem value (v : Value s w t bare) (h : Stream s) : Single w := by
  unfold Value at v
  dsimp only at v
  split at v
  · rw [←v.2.1]; exact h.here
  split at v
  · obtain ⟨_,_,fields,q⟩ := v
    exact qualified q h.place (dotted fields h.advance h.here) (h.advance.span fields.span)
  · rw [←v.2.1]; exact h.here

theorem integerSpelling (name : Option String) (n : Int) (valid : ∀ k ∈ name, Single k) :
    Single (Frame.integerSpelling name n) := by
  have digits := integer n
  unfold Frame.integerSpelling
  cases name
  case some k =>
    have typed := valid k rfl
    dsimp only
    split <;> repeat' first | apply Single.append | exact typed | exact digits | decide
  case none =>
    dsimp only
    split <;> repeat' first | exact digits | apply Single.append | decide

private theorem rowValue (h : RowValue s v t) (input : Stream s) : Single v := by
  unfold RowValue at h
  split at h
  · rw [←h.1]; exact input.here
  split at h
  · rw [←h.2.1]; exact input.here
  split at h
  · rw [←h.1]
    unfold Frame.Family.NumberCell.spelling
    apply integerSpelling
    intro k mem
    obtain ⟨i,_,rfl⟩ := Option.map_eq_some.mp mem
    exact (input.safe (t:={s with pos:=s.pos+i}) rfl).1
  exact value h input

private theorem tokenText (h : Stream s) (stop : Nat) : Single (DeclarationFamily.tokenText s stop) := by
  unfold DeclarationFamily.tokenText
  split
  · exact (h.safe (t:=s) rfl).1
  · unfold DeclarationFamily.tokenSpan
    generalize stop - s.pos = n
    induction n with
    | zero => exact (by decide : Single "")
    | succ n ih =>
      rw [Nat.fold_succ]
      have fresh := (h.safe (t:={s with pos := s.pos+n}) rfl).1
      dsimp only
      apply Single.append _ fresh
      split
      · exact ih.append (by decide : Single " ")
      · exact ih

private theorem textual (v : Declared.Textual s w t) (h : Stream s) : Single w := by
  have same : DeclarationFamily.tokenText s t.pos = w := by
    unfold Declared.Textual at v
    split at v
    · obtain ⟨_,_,_,_,_,eq⟩ := v; exact eq
    · exact v.2.2.2
  rw [←same]
  exact tokenText h _

private theorem entries {P : Reading String}
    (clean : ∀ {s x t}, P s x t → Stream s → Single x)
    (step : ∀ {s x t}, P s x t → Span s t ∧ s.pos < t.pos)
    (values : RowCells P comma flag s xs t) (h : Stream s) : Written xs := by
  induction values with
  | nil => simp [Written]
  | cons req v _ ih =>
    have here := h.span req.span
    exact List.forall_mem_cons.mpr ⟨clean v here,ih (here.span (step v).1)⟩

theorem cells (values : RowCells RowValue comma flag s xs t) (h : Stream s) : Written xs :=
  entries rowValue RowValue.span values h

private theorem bound (h : Single v) : Single (DeclarationFamily.boundSpelling f v) := by
  unfold DeclarationFamily.boundSpelling
  split <;> repeat' first | exact h | apply Single.append | decide

private theorem defaults (h : Declared.Defaults s fs xs) : Written (xs.map (·.text)) := by
  induction fs generalizing xs with
  | nil => cases h; simp [Written]
  | cons _ _ ih =>
    obtain ⟨_,⟨_,_,line,rfl⟩,_,rest,rfl⟩ := h
    exact List.forall_mem_cons.mpr ⟨bound line,ih rest⟩

private theorem spelling (values : Declared.Chosen p sep n fs s xs t) (h : Stream s) : Written (xs.map (·.text)) := by
  induction values with
  | nil => simp [Written]
  | omitted _ tail => exact defaults tail
  | cons _ mark v _ ih =>
    have here := h.span mark.span
    refine List.forall_mem_cons.mpr ⟨?_,ih (here.span v.progress.1)⟩
    obtain ⟨_,term,rfl⟩ := v
    apply bound
    unfold Declared.Spelling at term
    split at term
    · rw [term.2]
      split
      · exact tokenText here _
      · exact (by decide : Single "")
    · exact textual term here

private theorem inserts (h : Declared.Inserts origin gap fs xs) : Written (xs.map (·.text)) := by
  induction h with
  | empty => simp [Written]
  | more first _ ih =>
    unfold Declared.Inserted at first
    split at first
    · obtain ⟨_,_,line,rfl⟩ := first
      exact List.forall_mem_cons.mpr ⟨bound line,ih⟩
    · obtain ⟨_,line,rfl⟩ := first
      exact List.forall_mem_cons.mpr ⟨line,ih⟩

private theorem arranged (values : Declared.Arranged origin p fs s xs t) (h : Stream s) :
    Written (xs.map (·.text)) := by
  unfold Declared.Arranged at values
  split at values
  · exact spelling values h
  · contradiction
  · obtain ⟨_,raw,_,_,_,_,_,body,rfl⟩ := values
    have all := spelling raw h
    simp only [List.map_append,List.map_take,List.map_drop]
    exact Written.append (Written.append (fun _ hit => all _ (List.mem_of_mem_take hit)) (inserts body))
      (fun _ hit => all _ (List.mem_of_mem_drop hit))

private theorem inputs (doc : Declared.Document (Declared.Application origin fs mode) path row n u) :
    Environment u.bindings ∧ Omitted u ∧ Saved u := by
  obtain ⟨ts,scan,t,spec,_⟩ := doc
  obtain ⟨_,_,_,name,_,_,_,xs,⟨_,hs,_⟩,eq,_⟩ := spec
  rw [eq]
  exact bound_single (arranged hs ((stream scan).advance.span (name.span.1.trans Declared.opening_span)))

theorem arguments (doc : Declared.Document (Declared.Application origin fs mode) path row n u) :
    Environment u.bindings := (inputs doc).1

theorem omitted (doc : Declared.Document (Declared.Application origin fs mode) path row n u) :
    Omitted u := (inputs doc).2.1

theorem saved (doc : Declared.Document (Declared.Application origin fs mode) path row n u) :
    Saved u := (inputs doc).2.2

theorem Saved.scoped_ {u : DeclarationFamily.Use} (h : Saved u) : Saved (u.scoped n active) := by
  unfold DeclarationFamily.Use.scoped
  dsimp only
  split <;> exact h

end Lines

end ViveProofs.Parser.Family
