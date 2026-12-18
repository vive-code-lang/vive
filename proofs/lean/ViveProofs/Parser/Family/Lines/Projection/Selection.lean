-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Replace.Reader
import ViveProofs.Parser.Family.Lines.Projection.Bindings
import ViveProofs.Parser.Family.Lines.Substitution
import ViveProofs.Parser.Family.Projection.Rows
import ViveProofs.Parser.Layout.Template.Reader

/-! A projected table reads literal or named values after
    interpolation of its header. Rejoining placeholder tokens
    preserves their characters and binding preserves LF freedom. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Vive.Source (Line)
namespace Projection
open Vive.Surface (Token)
open Vive.Surface.Frame (rowTemplate bindName)
open Vive.Surface.Frame.RowBinding (bound?)
open Vive.Surface.Frame.FamilyDirective (bindToken operands selector)
open Parser.Layout.Template (letters preserved)
open Parser.Family.Projection (Selected)

private theorem indexed {ts : Array Token} (all_ : ∀ x ∈ ts.toList, SingleToken x) (i : Nat) :
    SingleToken ts[i]! := by
  by_cases bound : i < ts.size
  · rw [getElem!_pos ts _ bound]; exact all_ _ (Array.mem_toList_iff.mpr (Array.getElem_mem bound))
  · rw [getElem!_neg ts _ bound]; exact SingleToken.plain rfl (by decide : Single "")

theorem whole {ts : Array Token} (all_ : ∀ x ∈ ts.toList, SingleToken x) : Stream {path,tokens:=ts} := by
  constructor
  intro t eq
  change t.tokens = ts at eq
  unfold token
  rw [eq]
  cases hit : ts[t.pos+0]? with
  | some x => exact all_ x (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit))
  | none =>
    change SingleToken { (ts.back?.getD default) with text := "<eof>" }
    rw [←Array.back!_eq_back?]
    exact (indexed all_ _).rename (by decide : Single "<eof>")

open Vive.Surface in
/-- Joining unmarked source words introduces no private spelling. -/
private theorem joined_plain (ts : Array Token) (i k : Nat) (h : ∀ j : Nat, ts[j]!.role = .ordinary) :
    Frame.Template.joinedRole ts i k = .ordinary := by
  unfold Frame.Template.joinedRole
  split
  · exact h _
  · dsimp only
    conv => lhs; enter [1,1,1]; whnf
    simp only [h,Bool.false_eq_true,ite_false,pure_bind]
    let step := fun (a : Nat) (r : MProd Frame.LocalMarks Nat) =>
      (pure (.yield ⟨r.fst,r.snd + ts[a]!.text.length⟩) : Id (ForInStep (MProd Frame.LocalMarks Nat)))
    have empty : (forIn [i:k] ⟨[],0⟩ step).run.fst = [] := by
      simp only [Std.Range.forIn_eq_forIn_range',List.forIn_eq_foldlM,Id.run,pure_bind]
      simp only [bind,pure,Functor.map,←List.foldl_eq_foldlM]
      apply List.foldlRecOn (motive := fun r : ForInStep (MProd Frame.LocalMarks Nat) => r.value.fst = [])
      · rfl
      · intro r clean j _
        cases r <;> exact clean
    conv => lhs; enter [1,1,1]; change ((forIn [i:k] ⟨[],0⟩ step).run.fst).reverse; rw [empty]
    rfl

theorem rejoined (scan : Vive.Surface.lex p src n = .ok ts) : ∀ x ∈ (rowTemplate ts).toList, SingleToken x := by
  intro x mem
  have plain (j : Nat) : ts[j]!.role = .ordinary := by
    by_cases bound : j < ts.size
    · rw [getElem!_pos ts j bound]
      exact lexical scan (Array.mem_toList_iff.mpr (Array.getElem_mem bound))
    · rw [getElem!_neg ts _ bound]
      rfl
  apply SingleToken.plain
  · obtain ⟨i,_,_,entry⟩ := (Parser.Layout.Template.source ts).member mem
    rw [entry.origin]
    exact joined_plain _ _ _ plain
  intro lf
  have raw : '\n' ∈ letters (rowTemplate ts).toList := List.mem_flatMap.mpr ⟨x,mem,lf⟩
  rw [preserved] at raw
  obtain ⟨t,idx,bad⟩ := List.mem_flatMap.mp raw
  rcases Grammar.Lexer.lex_member scan idx with done | real
  · rw [done] at bad; exact (by decide : Single "<eof>") bad
  · exact real.line _ bad rfl

theorem bindToken_eq (sources env ts i t) : bindToken sources env ts i t =
    if Vive.Surface.Frame.RowBinding.literal sources env ts i t then t else (bound? env t).getD t := by
  unfold bindToken
  cases bound? env t <;> simp

private theorem selectedToken {t : Token} (clean : SingleToken t) (lexical := false) (part := t.part) : SingleToken {t with lexical,part} := by
  refine ⟨clean.text,?_,?_⟩
  · cases role : t.role <;> simpa [Token.placeKey,role] using clean.place
  · intro s hs
    have kept := clean.member s hs
    have aligned : ({t with text := s, lexical,part} : Token).privateSpelling? s =
        ({t with text := s} : Token).privateSpelling? s := rfl
    cases spelling : ({t with text := s} : Token).privateSpelling? s <;>
      simp_all [Token.operandName] <;> split <;> simp_all

theorem boundToken {t : Token} (h : Environment env) (clean : SingleToken t) :
    SingleToken (bindToken sources env ts i t) := by
  rw [bindToken_eq]
  split
  · exact clean
  have lookup (key) : Single (env.getD key t.text) := by
    rw [Std.HashMap.getD_eq_getD_getElem?]
    cases hit : env[key]? with
    | none => exact clean.1
    | some v => exact h _ _ hit
  unfold bound?
  split
  · cases hit : env[Vive.Surface.Frame.RowBinding.firstKey env t]? with
    | none => exact clean
    | some v => exact SingleToken.plain rfl (h _ _ hit)
  dsimp only
  split
  · exact clean
  apply (selectedToken clean).rename
  change Single (bindName env t.text)
  unfold bindName
  split
  · exact lookup _
  split
  · exact (clean.1.takeWhile _).append (substituted_text (clean.1.drop _) h)
  · exact substituted_text clean.1 h

/-- Looking up an ordinal reads the supplier of that one-character slice. -/
theorem supplierAt (k : Vive.Surface.Frame.LocalKey) (offset : Nat) :
    (k.slice offset 1).modules.lookup 0 = k.modules.lookup offset := by
  change (k.modules.filterMap fun (i,x) =>
    if offset ≤ i && i < offset+1 then some (i-offset,x) else none).lookup 0 = _
  generalize k.modules = entries
  induction entries with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨i,x⟩ := item
    by_cases same : i = offset
    · subst i; simp [List.lookup]
    · have outside : ¬(offset ≤ i ∧ i < offset+1) := by omega
      have diff : (offset == i) = false := by simp [Ne.symm same]
      simpa [List.lookup,outside,diff] using ih

section
open Vive.Surface Vive.Surface.Frame

private theorem unquote (ok : Single s) : Single (s.replace "`" "") := by
  have sub {xs ys} (h : Text.Replaces ['`'] [] xs ys) : ys.Sublist xs := by
    induction h with
    | stop => exact .slnil
    | hit _ _ ih => exact ih.cons _
    | skip _ _ ih => exact ih.cons₂ _
  exact fun hit => ok ((sub (Text.replacement s "`" "" (by decide))).subset hit)

private abbrev MarkedParts := MProd LocalMarks (MProd Nat String)

private theorem markedParts (holes : LocalMarks) (b : MarkedParts)
    (step : Nat × LocalMark → MarkedParts → Id (ForInStep MarkedParts))
    (ok : Single b.snd.snd)
    (preserves : ∀ x b, Single b.snd.snd → ∃ n, step x b = .yield n ∧ Single n.snd.snd) :
    Single (forIn holes b step).snd.snd := by
  induction holes generalizing b with
  | nil => exact ok
  | cons x xs ih =>
    obtain ⟨n,hit,clean⟩ := preserves x b ok
    rw [List.forIn_cons,hit]
    exact ih n clean

/-- Each rendered piece comes from a slice of the token. Removing its
    backticks preserves the original physical line. -/
theorem renderedName {t : Token} (ok : Single t.text) :
    Single (Logical.renderedName t).text := by
  unfold Logical.renderedName
  split
  · exact ok
  dsimp only
  split
  · exact ok
  split
  · unfold RowBinding.compose
    apply Single.append _ (unquote (ok.drop _))
    apply markedParts _ _ _ (by decide : Single "")
    rintro ⟨start,key⟩ b clean
    dsimp only
    split
    · exact ⟨_,rfl,clean⟩
    · exact ⟨_,rfl,(clean.append (unquote (ok.extract _ _))).append (unquote (ok.extract _ _))⟩
  · exact unquote ok

end

theorem operand (s : Scanned path line n ts) (h : Environment env)
    (mem : t ∈ operands sources env (rowTemplate ts) start) : Single t.text := by
  unfold operands at mem
  simp only [←Array.mem_toList_iff,Array.toList_mapIdx,Array.toList_extract,
    List.extract_eq_drop_take] at mem
  obtain ⟨i,hi,rfl⟩ := List.mem_mapIdx.mp mem
  have part := List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem hi))
  exact renderedName (boundToken h (rejoined (scanned_iff.mpr s) _ part)).text

private theorem supplied {nm : String} (s : Staged.Supply src env nm computed codes) (h : Available src) : Books codes := by
  unfold Staged.Supply at s
  split at s
  · exact h _ s
  · rw [s]
    exact init

open Vive.Surface.Frame in
private theorem slotText (line : Single text) : Single (slotName text) := by
  have bound (s : String) (h : Single s) : Single (Family.bindingName s) := by
    unfold Family.bindingName
    split
    · exact h
    dsimp only
    split
    · exact h.memberName
    · exact ((by decide : Single "`").append h.memberName).append (by decide)
  unfold slotName Family.operandKey
  split
  · apply bound
    unfold Family.unbraced
    split
    · exact line.extract _ _
    · exact line
  split
  · exact bound _ line
  · exact line

private theorem boundCell (ready : SingleToken (bindToken sources env ts i t)) (cell : Bool) :
    SingleToken (bindToken sources env ts i t cell) := by
  unfold bindToken at ready ⊢
  cases hit : bound? env t <;> simp [hit] at ready ⊢
  · exact ready
  split <;> simp_all
  split
  · exact selectedToken ready _ _
  · exact ready

private theorem prepared (s : Scanned path line n ts) (h : Environment env) (start : Nat) :
    Stream {path,tokens := (selector sources env (rowTemplate ts) start).tokens} := by
  have all_ := rejoined (scanned_iff.mpr s)
  unfold selector
  dsimp only
  split
  · exact whole all_
  split
  · split
    · exact whole all_
    apply whole
    intro x mem
    rcases Array.mem_or_eq_of_mem_setIfInBounds (Array.mem_toList_iff.mp mem) with old | rfl
    · exact all_ _ (Array.mem_toList_iff.mpr old)
    exact (indexed all_ start).rename (slotText (indexed all_ start).text)
  apply whole
  rw [Array.toList_mapIdx]
  intro x mem
  obtain ⟨i,hi,rfl⟩ := List.mem_mapIdx.mp mem
  have clean := all_ _ (List.getElem_mem hi)
  split
  · exact clean
  · have ready := boundToken (sources := sources) (ts := rowTemplate ts) (i := i) h clean
    have ready := boundCell ready (sources.isEmpty && (rowTemplate ts)[start]!.text == "[")
    unfold Vive.Surface.Frame.FamilyDirective.rowNumber
    split
    · exact ready.rename (((by decide : Single "(").append ready.1).append (by decide : Single ")"))
    · exact ready

theorem loopValues (h : Staged.Loop books path (rowTemplate ts) env f sources) (scan : Scanned path line n ts)
    (available : Available books) (bounds : Environment env) : ∀ vs ∈ f.rows.toList, Written vs.toList := by
  obtain ⟨b,t,codes,start,_,_,_,sel,⟨_,_,_,head,_⟩,supply,src,rows,_,delivered,rfl⟩ := h
  have clean : Stream start := by
    unfold Staged.Input at src
    dsimp only at src
    split at src
    · obtain ⟨_,read,rfl,_⟩ := src
      exact stream (scanned_iff.mp read)
    · obtain ⟨rfl,_⟩ := src
      exact ⟨(prepared (sources:=sources) scan bounds t.pos).safe⟩
  change ∀ vs ∈ sel.rows.toList, Written vs.toList
  rw [delivered.value.2]
  apply positions b
  rcases rows.kind with limit | lit | ⟨_,same,sel⟩
  · exact counted limit
  · exact literal lit head.fields clean
  · cases same; exact byName sel (supplied supply available)

theorem selected (h : Selected codes path ts env f) (scan : Scanned path line n ts) (books : Books codes) (bounds : Environment env) :
    ∀ vs ∈ f.rows.toList, Written vs.toList := by
  apply loopValues h scan _ bounds
  intro cs eq
  cases eq
  exact books

end Projection

end Lines

end ViveProofs.Parser.Family
