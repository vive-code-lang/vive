-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Projection.Prefix
import ViveProofs.CoreSyntax.Headers.Codes
import Vive.Source.Module.Collections

/-! Even a deferred code declaration read directly from a byte cursor
    supplies only words from individual physical lines. -/
namespace ViveProofs.Parser.Family.Lines.Projection
open Vive.Source (lineTokens)
open Vive.Source.Headers (codeBody)
open CoreSyntax (LineBoundary Tokens Token)

private theorem extract_empty (miss : ¬∃ cs, Text.Suffix s i cs) (j : Nat) :
    s.extract ⟨i⟩ ⟨j⟩ = "" := by
  have empty {cs k} (at_ : Text.Suffix s k cs) : String.extract.go₁ cs ⟨k⟩ ⟨i⟩ ⟨j⟩ = [] := by
    induction cs generalizing k with
    | nil => rfl
    | cons x xs ih =>
      have ne : k ≠ i := fun eq => miss ⟨_,eq ▸ at_⟩
      rw [String.extract.go₁,if_neg (fun eq => ne (String.Pos.mk.inj eq))]
      exact ih at_.tail
  cases s with
  | mk cs =>
    rw [String.extract]
    split
    · rfl
    · exact congrArg String.mk (empty (Text.Suffix.start _))

private theorem line_words (h : Tokens s stop i ts) (line : LineBoundary s i stop) :
    Written (ts.map (Token.text s)) := by
  have later {i j} (b : LineBoundary s i stop) (lo : i ≤ j) (hi : j ≤ stop) : LineBoundary s j stop :=
    ⟨hi,b.valid,fun k le lt => b.before k (Nat.le_trans lo le) lt,b.atEnd⟩
  induction h with
  | eof | comment => simp [Written]
  | gap inside _ _ ih => exact ih (later line (by omega) inside)
  | openParen inside _ _ ih | closeParen inside _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨by simp [Token.text,Single],ih (later line (by omega) inside)⟩
  | @word i j tail extent positive rest ih =>
    by_cases start : ∃ cs, Text.Suffix s i cs
    · obtain ⟨cs,begin_⟩ := start
      have read := (CoreSyntax.physicalLine_iff (Nat.le_trans line.ordered line.valid)).mpr
        ⟨line,_,.word extent positive rest,rfl⟩
      obtain ⟨part,_,first,_,lex⟩ := (CoreSyntax.Unicode.physicalLine_iff begin_).mp read
      rw [←(CoreSyntax.Unicode.tokens_iff (String.mk part)).mpr lex]
      exact words first.noLF
    · refine List.forall_mem_cons.mpr ?_
      exact ⟨by simp [Token.text,extract_empty start,Single],ih (later line (Nat.le_of_lt positive) extent.ordered.2)⟩

theorem codeBody_rows (input : Raw d.body) (read : codeBody text c d (depth:=depth) = (stop,result)) :
    Raw result.body := by
  rw [codeBody] at read
  split at read
  · rename_i inside
    let row := c.row text
    let ws := lineTokens row.slice
    change (if depth == 0 && Vive.Source.Rows.topLevel row.slice then (c,d) else
      codeBody text row.after (CoreSyntax.Headers.codeLine d row ws) (depth:=Vive.Source.Headers.memberDepth depth ws)) = (stop,result) at read
    split at read
    · cases read; exact input
    · apply codeBody_rows _ read
      unfold CoreSyntax.Headers.codeLine
      split
      · exact input
      · obtain ⟨bound,ts,h,eq⟩ := (CoreSyntax.physicalLine_iff (Nat.le_of_lt inside)).mp
          ⟨rfl,rfl⟩
        change ts.map (Token.text text) = ws at eq
        have safe : Written ws := eq ▸ line_words h bound
        intro x hx
        simp only [Array.push_toList,List.mem_append,List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact input _ hx
        · exact safe
  · cases read; exact input
termination_by text.utf8ByteSize - c.byte
decreasing_by exact c.progress ‹_›

private theorem header_words (row : Vive.Source.Rows.HeaderRow) : Written (lineTokens row.slice) := by
  obtain ⟨bound,ts,h,eq⟩ := (CoreSyntax.physicalLine_iff row.within).mp
    ⟨row.ends.symm,rfl⟩
  change ts.map (Token.text row.slice.str) = lineTokens row.slice at eq
  exact eq ▸ line_words h bound

theorem codeDeclaration_rows (input : Written line.words) :
    Raw (Vive.Source.Headers.codeDeclaration text c line).2.body := by
  unfold Vive.Source.Headers.codeDeclaration
  dsimp only
  split
  · exact declaration_raw (form_written input) (by simp [Raw])
  · generalize made : codeBody text c {header := line} = pair
    obtain ⟨s,raw⟩ := pair
    exact declaration_raw (form_written input) (codeBody_rows (by simp [Raw]) made)

open Vive.Source (codeHeaders)

private theorem remapped (e : Option Vive.Surface.Frame.Expansion) (d : Vive.Source.Declaration)
    (ok : Raw d.body) : Raw (e.elim d (Vive.Source.locateDeclaration · d)).body := by
  cases e with
  | none => exact ok
  | some img => exact located img ok

private theorem publicWords (row : Vive.Source.Rows.HeaderRow) :
    Written (Vive.Source.catalogWords row.slice) :=
  bindCatalogName (fun _ mem => header_words row _ (List.mem_of_mem_drop mem))

private theorem read_rows (input : Raw d.body)
    (h : Vive.Surface.Frame.FamilyColumns.read scope sites r stop d = .ok out) : Raw out.body := by
  unfold Vive.Surface.Frame.FamilyColumns.read at h
  simp only [pure_bind] at h
  split at h
  · exact bound_rows input h
  · split at h
    · cases h; exact input
    · simpa using bound_rows input (by simpa using h)

theorem codeHeaders_books : Books (codeHeaders file rows types expansion scope) := by
  unfold codeHeaders
  dsimp only
  apply Array.foldl_induction (fun _ s => Books s) init
  intro i codes inv
  generalize rows[i] = row
  dsimp only [Id.run]
  split <;> try exact inv
  split
  · split
    · exact inv.variant _ _
    · exact inv
  split <;> try exact inv
  let site : Vive.Source.Line := ⟨row.number,Vive.Source.catalogWords row.slice,file,1⟩
  have raw := codeDeclaration_rows (text := row.slice.str) (c := row.toRow.after) (line := site) (publicWords row)
  generalize Vive.Source.Headers.codeDeclaration row.slice.str row.toRow.after site = pair at raw ⊢
  obtain ⟨_,d⟩ := pair
  split <;> try exact inv
  rename_i read
  split <;> try exact inv
  rename_i dec
  refine declared inv ?_ dec
  apply remapped
  exact read_rows (expandedMembers (annotated raw)) read

end ViveProofs.Parser.Family.Lines.Projection
