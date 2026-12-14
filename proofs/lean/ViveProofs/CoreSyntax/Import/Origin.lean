-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Import.Group
import ViveProofs.CoreSyntax.Import.Targets

/-! Consequences of the source import grammar for each emitted Core
    directive and its location in the authored token stream. -/
namespace ViveProofs.CoreSyntax.Import
open Vive.Source (FileImport ImportKind)
open Vive.Surface (Cursor)
open ViveProofs.Parser

theorem Alias.span (h : Alias s initial name t) : Span s t := by
  unfold Alias at h
  split at h
  · rw [←h.2]; exact Span.advance.trans .advance
  · rw [←h.2]; exact .refl

theorem Selection.span (h : Selection s name t) : Span s t := by
  obtain ⟨_,end_,_⟩ := h
  split at end_
  · rw [←end_.2]; exact (Span.advance.trans .advance).trans .advance
  · rw [←end_.2]; exact .advance

theorem Members.span (h : Members s names t) : Span s t := by
  unfold Members at h
  split at h
  · obtain ⟨_,xs,_,rfl⟩ := h
    exact Span.advance.trans ((xs.span (fun a => a.span)).trans .advance)
  · rw [←h.2]; exact .refl

theorem Bind.span (h : Bind s dep d t) : Span s t := by
  unfold Bind at h
  split at h
  · rw [←h.2.2]; exact .refl
  · obtain ⟨_,_,_,alias,_,names,_,_⟩ := h
    exact alias.span.trans names.span

theorem Provider.span (h : Provider kind s d t) : Span s t := by
  obtain ⟨_,_,target,bind⟩ := h
  refine Span.trans ?_ bind.span
  split at target
  · rw [←target.2.2.2]; exact .advance
  · obtain ⟨_,_,xs,_⟩ := target
    exact Span.advance.trans xs.span

private theorem Bind.output (h : Bind s dep d t) (path : Path dep.label) :
    d.line = dep.line ∧ d.kind = dep.kind ∧ Directive d.words ∧ (d.public_ → d.selected ≠ #[]) := by
  unfold Bind at h
  cases read : dep.protocol? with
  | some lib =>
    simp only [read,Option.isSome_some,↓reduceIte] at h
    obtain ⟨private_,rfl,_⟩ := h
    exact ⟨rfl,rfl,by rw [FileImport.words,read]; exact .lib lib,fun p => (private_ p).elim⟩
  | none =>
    simp only [read,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at h
    obtain ⟨name,_,members,_,id_,_,listed,rfl⟩ := h
    refine ⟨rfl,rfl,?_,listed⟩
    have unchanged : ({dep with alias := some name,selected := members} : FileImport).protocol? = none := read
    rw [FileImport.words,unchanged]
    exact .qualified path id_

/-- The site and kind come from this provider, and a public import
    always lists the exact members to be re-exported. -/
theorem Provider.output (h : Provider kind s d t) :
    d.line = (token s).line ∧ d.kind = kind ∧ Directive d.words ∧ (d.public_ → d.selected ≠ #[]) := by
  obtain ⟨name,_,target,bind⟩ := h
  apply bind.output
  unfold FileImport.label
  split at target
  · rename_i path
    simp only [path,↓reduceIte]
    exact .inl ((Text.endsWith_iff _ _).mp target.2.2.1)
  · rename_i module_
    simp only [module_,Bool.false_eq_true,↓reduceIte]
    exact .inl ⟨(name.replace "." "/").toList,by simp⟩

private structure Sites (lo hi : Nat) (ts : List Vive.Surface.Token) : Prop where
  live : ts ≠ []
  between : ∀ t ∈ ts, lo ≤ t.line ∧ t.line ≤ hi
  order : ts.Pairwise (fun x y => x.line ≤ y.line)

private theorem Sites.earlier (h : Sites lo hi ts) (start : a ≤ lo) : Sites a hi ts :=
  ⟨h.live,fun t mem => ⟨Nat.le_trans start (h.between t mem).1,(h.between t mem).2⟩,h.order⟩

private theorem Tokens.sites (h : Tokens chars site depth pre tail ts) :
    Sites site.line (Grammar.Lexer.advance site pre).line ts := by
  induction h with
  | end_ | newline => exact ⟨by simp,by simp [Vive.Surface.Site.token],by simp⟩
  | @next depth c cs piece rest at_ pre tail ts _ _ _ _ ih =>
    rw [Grammar.Lexer.advance_append]
    have earlier : at_.line ≤ (Grammar.Lexer.advance at_ piece).line := by
      rw [Grammar.Lexer.advance_line]; omega
    have same := ih.earlier earlier
    cases (Grammar.Lexer.select c cs).emitted piece with
    | none => exact same
    | some word =>
      have last : at_.line ≤ (Grammar.Lexer.advance (Grammar.Lexer.advance at_ piece) pre).line := by
        rw [Grammar.Lexer.advance_line]; omega
      exact ⟨by simp [emitted],List.forall_mem_cons.mpr ⟨⟨Nat.le_refl _,last⟩,same.between⟩,
        .cons (fun t mem => (same.between t mem).1) same.order⟩

private theorem Sites.size (h : Sites lo hi (s : Cursor).tokens.toList) : 0 < (s : Cursor).tokens.size := by
  simpa using List.length_pos_iff.mpr h.live

private theorem line_at (live : 0 < (s : Cursor).tokens.size) :
    (token s).line = (s.tokens[min s.pos (s.tokens.size-1)]'(by omega)).line := by
  by_cases read : s.pos < s.tokens.size
  · simp [token,read,Nat.min_eq_left (by omega : s.pos ≤ s.tokens.size-1)]
  · simp [token,read,Cursor.terminal,Array.back?,Nat.min_eq_right (by omega : s.tokens.size-1 ≤ s.pos),
      Array.getElem?_eq_none (show s.tokens.size ≤ s.pos by omega),
      show s.tokens.size - 1 < s.tokens.size by omega]

private theorem Sites.at_ (h : Sites lo hi (s : Cursor).tokens.toList) :
    lo ≤ (token s).line ∧ (token s).line ≤ hi := by
  rw [line_at h.size]
  apply h.between
  simp

private theorem Sites.after (h : Sites lo hi (s : Cursor).tokens.toList) (step : Span s t) : Sites lo hi t.tokens.toList := by
  rw [step.tokens]; exact h

private theorem Sites.before (h : Sites lo hi (s : Cursor).tokens.toList) (step : Span s t) : (token s).line ≤ (token t).line := by
  rw [line_at h.size,line_at (h.after step).size]
  simp only [step.tokens]
  have less := step.forward
  have live := h.size
  let i := min s.pos (s.tokens.size-1)
  let j := min t.pos (s.tokens.size-1)
  have a : i < s.tokens.toList.length := by simp only [Array.length_toList]; omega
  have b : j < s.tokens.toList.length := by simp only [Array.length_toList]; omega
  change s.tokens.toList[i].line ≤ s.tokens.toList[j].line
  by_cases eq : i = j
  · simp [eq]
  exact List.pairwise_iff_getElem.mp h.order i j a b (by omega)

structure Batch (kind : ImportKind) (lo hi : Nat) (ds : List FileImport) : Prop where
  between : ∀ d ∈ ds, lo ≤ d.line ∧ d.line ≤ hi
  order : ds.Pairwise (fun x y => x.line ≤ y.line)
  issued : ∀ d ∈ ds, d.kind = kind ∧ Directive d.words ∧ (d.public_ → d.selected ≠ #[])

private theorem Batch.widen (h : Batch k lo hi ds) (lower : a ≤ lo) (upper : hi ≤ b) : Batch k a b ds :=
  ⟨fun d mem => ⟨Nat.le_trans lower (h.between d mem).1,Nat.le_trans (h.between d mem).2 upper⟩,h.order,h.issued⟩

private theorem prepend (p : Provider k s d t) (sites : Sites lo hi s.tokens.toList)
    (tail : Batch k (token t).line hi ds) : Batch k (token s).line hi (d::ds) := by
  have next := tail.widen (sites.before p.span) (Nat.le_refl _)
  obtain ⟨source,info⟩ := p.output
  rw [←source] at next ⊢
  exact ⟨List.forall_mem_cons.mpr ⟨⟨Nat.le_refl _,source ▸ sites.at_.2⟩,next.between⟩,
    .cons (fun d mem => (next.between d mem).1) next.order,List.forall_mem_cons.mpr ⟨info,next.issued⟩⟩

private theorem commas (h : Commas (Provider k) s ds t) (sites : Sites lo hi s.tokens.toList) :
    Batch k (token s).line hi ds := by
  induction h with
  | stop _ => exact ⟨by simp,by simp,by simp⟩
  | more _ p _ ih =>
    have after := sites.after .advance
    exact (prepend p after (ih (after.after p.span))).widen (sites.before .advance) (Nat.le_refl _)

private theorem Group.batch (h : Group s ds t) (sites : Sites lo hi s.tokens.toList) :
    Batch (if (token s).text == "pub" then .publish else .plain) lo hi ds.toList := by
  let start := if (token s).text == "pub" then advance s else s
  have move : Span s start := by unfold start; split <;> first | exact .advance | exact .refl
  obtain ⟨_,_,items,_⟩ := h
  have input := sites.after (move.trans .advance)
  generalize ds.toList = xs at items ⊢
  cases items with
  | first p rest =>
    exact (prepend p input (commas rest (input.after p.span))).widen input.at_.1 (Nat.le_refl _)

/-- Providers stay in source order, including on continuation lines.
    Each emitted row derives the lowered Core import grammar. -/
theorem WrittenGroup.batch (h : WrittenGroup path text r deps skip) :
    ∃ kind, Batch kind r.number (r.number + skip.lines + 1) deps.toList := by
  obtain ⟨_,tokens,_,_,_,⟨pre,tail,_,scan,same,rfl⟩,group,rfl⟩ := h
  simp only [Array.toList_empty,List.nil_append] at same
  have sites := scan.sites
  rw [←same] at sites
  have info := group.batch sites
  refine ⟨_,info.widen (Nat.le_refl _) ?_⟩
  unfold Vive.Source.Rows.Cursor.extent Vive.Source.Rows.Row.after stopAt
  dsimp only
  split <;> dsimp only <;> omega

end ViveProofs.CoreSyntax.Import
