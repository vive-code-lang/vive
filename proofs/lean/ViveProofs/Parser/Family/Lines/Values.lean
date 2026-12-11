-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Bindings
import ViveProofs.Parser.Family.Named.Source
import ViveProofs.Grammar.Lexer.Locations

/-! Family arguments preserve their token spelling, including
    quoted bytes. Tokens and reconstructed dotted paths exclude LF. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Vive.Surface

structure Stream (s : Cursor) : Prop where
  safe : ∀ {t : Cursor}, t.tokens = s.tokens → Single (token t).text

theorem Stream.here (h : Stream s) : Single (token s).text := h.safe rfl

theorem Stream.span (h : Stream s) (move : Span s t) : Stream t := ⟨fun eq => h.safe (eq.trans move.tokens)⟩

theorem Stream.advance (h : Stream s) : Stream (advance s) := h.span .advance

theorem stream (scan : Scanned path row n ts) : Stream {path,tokens:=ts} := by
  constructor
  intro s eq
  have same : s.tokens = ts := eq
  have at_ : token s ∈ ts.toList := by rw [←same]; exact Terminal.member (same.symm ▸ scan.terminal)
  rcases Grammar.Lexer.lexMixed_member (scanned_iff.mpr scan) at_ with eof | lex
  · rw [eof]; exact (by decide : Single "<eof>")
  · exact fun h => lex.line _ h rfl

private theorem dotted (fields : Fields s xs t) (h : Stream s) (base_ : Single first) :
    Single (spelling first xs) := by
  induction fields generalizing first with
  | stop => exact base_
  | cons _ _ _ ih => exact ih h.advance.advance ((base_.append (by decide : Single ".")).append h.advance.here)

private theorem key (q : IndexKey s v t) (h : Stream s) : Single v := by
  simp only [IndexKey] at q
  split at q
  · rw [←q.2.2.2.1]
    exact (h.here.append (by decide : Single "::")).append h.advance.advance.advance.here
  · rw [←q.2.1]; exact h.here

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

private theorem qualified (q : Qualified bare stem s v t) (head : Single stem) (h : Stream s) : Single v := by
  unfold Qualified at q
  split at q
  · obtain ⟨_,_,_,fields,rfl⟩ := q
    exact dotted fields h.advance.advance.advance ((head.append (by decide : Single "::")).append h.advance.advance.here)
  · exact selections q head h

theorem value (v : Value s w t bare) (h : Stream s) : Single w := by
  unfold Value at v
  dsimp only at v
  split at v
  · rw [←v.2.1]; exact h.here
  split at v
  · obtain ⟨_,_,fields,q⟩ := v
    exact qualified q (dotted fields h.advance h.here) (h.advance.span fields.span)
  · rw [←v.2.1]; exact h.here

private theorem grouped {P : Reading String}
    (clean : ∀ {s x t}, P s x t → Stream s → Single x)
    (step : ∀ {s x t}, P s x t → Span s t ∧ s.pos < t.pos)
    (left : Single l) (right : Single r) (h : Grouped l r P s v t bare) (input : Stream s) : Single v := by
  unfold Grouped at h
  split at h
  · split at h
    · rw [←h.1]; exact left.append right
    · obtain ⟨xs,_,data,_,rfl,_⟩ := h
      have items : ∀ {s t ys}, Series P (Probe true ",") s ys t → Stream s → Written ys := by
        intro s t ys entries input
        induction entries with
        | last one _ => simpa [Written] using clean one input
        | next one more _ ih =>
          exact List.forall_mem_cons.mpr ⟨clean one input,ih (input.span ((step one).1.trans more.span))⟩
      exact (left.append ((items data input.advance).join (by decide))).append right
  · exact value h input

private theorem rowValue (h : RowValue s v t) (input : Stream s) : Single v := by
  unfold RowValue at h
  split at h
  · exact value h input
  · rw [←h.2.1]; exact input.here

private theorem argumentRow (h : ArgumentRow s v t) (input : Stream s) : Single v := by
  unfold ArgumentRow at h
  split at h
  · exact grouped rowValue RowValue.span (by decide) (by decide) h input
  · rename_i plain
    clear plain
    obtain ⟨xs,data,rfl⟩ := h
    have items : Written xs := by
      induction data with
      | last one _ => simpa [Written] using rowValue one input
      | next one more _ ih =>
        obtain ⟨_,rfl⟩ := more
        exact List.forall_mem_cons.mpr ⟨rowValue one input,ih (input.span one.span.1)⟩
    exact items.join (by decide)

private theorem joinedName (h : Stream s) (part : NamePart s.tokens i j word) : Single word := by
  have safe (k : Nat) (live : k < s.tokens.size) : Single s.tokens[k]!.text := by
    simpa [token,live,getElem!_pos s.tokens k live] using h.safe (t:={s with pos := k}) rfl
  cases part with
  | plain live _ => exact safe _ live
  | joined =>
    intro lf
    obtain ⟨tok,hits,lf⟩ := List.mem_flatMap.mp lf
    rw [Array.toList_extract] at hits
    obtain ⟨k,live,eq⟩ := Array.getElem_of_mem (Array.mem_toList.mp (List.mem_of_mem_drop (List.mem_of_mem_take hits)))
    rw [←eq,←getElem!_pos _ k live] at lf
    exact safe k live lf

private theorem actual (v : Argument packed s w t) (h : Stream s) : Single w := by
  unfold Argument at v
  split at v
  · rename_i hit
    obtain ⟨_,fields,rfl⟩ := v
    apply dotted fields (h.span ⟨rfl,Nat.le_of_lt (composed hit).progress⟩)
    cases composed hit with
    | single name => exact joinedName h name
    | qualified first _ _ last => exact ((joinedName h first).append (by decide : Single "::")).append (joinedName h last)
  · exact grouped argumentRow ArgumentRow.span (by decide) (by decide) v h

private theorem textual (v : Declared.Textual bare s w t) (h : Stream s) : Single w := by
  unfold Declared.Textual at v
  split at v
  · obtain ⟨_,_,_,_,rfl⟩ := v
    unfold DeclarationFamily.tokenText
    apply Written.join _ (by decide)
    intro x hit
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
    have fresh := h.safe (t:={s with pos := i}) rfl
    dsimp only
    split
    · exact (by decide : Single " ").append fresh
    · exact fresh
  · exact actual v h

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

private theorem spelling (values : Declared.Chosen p sep fs s xs t) (h : Stream s) : Written (xs.map (·.text)) := by
  induction values with
  | nil => simp [Written]
  | cons mark v _ ih =>
    have here := h.span mark.span
    refine List.forall_mem_cons.mpr ⟨?_,ih (here.span v.progress.1)⟩
    have term := v.1
    unfold Declared.Spelling at term
    split at term
    · simpa [term.2] using (by decide : Single "")
    · exact textual term here

private theorem inserts (h : Declared.Inserts origin gap fs xs) : Written (xs.map (·.text)) := by
  induction h with
  | empty => simp [Written]
  | more first _ ih =>
    obtain ⟨_,⟨ts,scan,t,v,_⟩,rfl⟩ := first
    exact List.forall_mem_cons.mpr ⟨textual v (stream scan),ih⟩

private theorem defaults (h : Declared.Defaults s env fs xs) : Written (xs.map (·.text)) := by
  induction fs generalizing env xs with
  | nil => cases h; simp [Written]
  | cons _ _ ih =>
    obtain ⟨_,_,line,_,rest,rfl⟩ := h
    exact List.forall_mem_cons.mpr ⟨line,ih rest⟩

private theorem arranged (values : Declared.Arranged origin p fs s xs t policy) (h : Stream s) :
    Written (xs.map (·.text)) := by
  unfold Declared.Arranged at values
  split at values
  · dsimp only [Declared.Positional] at values
    split at values
    · obtain ⟨_,_,given,rest,rfl⟩ := values
      rw [List.map_append]
      exact (spelling given h).append (defaults rest)
    · exact spelling values h
  · contradiction
  · obtain ⟨_,raw,_,_,_,_,_,body,rfl⟩ := values
    have all := spelling raw h
    simp only [List.map_append,List.map_take,List.map_drop]
    exact Written.append (Written.append (fun _ hit => all _ (List.mem_of_mem_take hit)) (inserts body))
      (fun _ hit => all _ (List.mem_of_mem_drop hit))

theorem arguments (doc : Declared.Document (Declared.Application origin fs mode) path row n u) : Environment u.bindings := by
  obtain ⟨ts,scan,t,spec,_⟩ := doc
  obtain ⟨xs,_,⟨_,hs,_⟩,_,eq⟩ := spec.2.2.2.2
  rw [eq]
  exact environment _ (arranged hs ((stream scan).span (Declared.afterFirst_span.trans Declared.opening_span)))

/-- Captures created by a forwarded name contain a complete operand
    from the same grammar as the caller's explicit arguments. -/
def Saved (u : DeclarationFamily.Use) :=
  ∀ v ∈ u.values.toList, ∀ text roles, v.supplied? = some (text,roles) → Single text

theorem saved (doc : Declared.Document (Declared.Application origin fs mode) path row n u) : Saved u := by
  obtain ⟨ts,scan,t,spec,_⟩ := doc
  obtain ⟨xs,_,⟨_,hs,_⟩,_,eq⟩ := spec.2.2.2.2
  have all := arranged hs ((stream scan).span (Declared.afterFirst_span.trans Declared.opening_span))
  intro v mem text roles got
  rw [eq] at mem
  change v ∈ (xs.filterMap DeclarationFamily.Operand.capture?).toArray.toList at mem
  rw [List.toList_toArray] at mem
  obtain ⟨x,member,hit⟩ := List.mem_filterMap.mp mem
  unfold DeclarationFamily.Operand.capture? at hit
  split at hit
  · cases hit
    cases q : x.supplied? <;> simp [q] at got
    rw [←got.1]
    exact all _ (List.mem_map.mpr ⟨x,member,rfl⟩)
  · contradiction

theorem Saved.scoped_ {u : DeclarationFamily.Use} (h : Saved u) : Saved (u.scoped n active) := by
  unfold DeclarationFamily.Use.scoped
  dsimp only
  split <;> exact h

end Lines

end ViveProofs.Parser.Family
