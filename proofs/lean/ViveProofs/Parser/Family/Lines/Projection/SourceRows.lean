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

theorem codeBody_rows (input : Raw d.body) (read : codeBody text c d layout = .ok (stop,result)) :
    Raw result.body := by
  rw [codeBody] at read
  split at read
  · rename_i inside
    let row := c.row text
    let ws := lineTokens row.slice
    change (if Vive.Source.codeBoundary layout row.slice then .ok ((if layout then c else row.after),d) else
      codeBody text row.after (CoreSyntax.Headers.codeLine d row ws) layout) = .ok (stop,result) at read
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
  · split at read
    · cases read; exact input
    · cases read
termination_by text.utf8ByteSize - c.byte
decreasing_by exact c.progress ‹_›

private theorem header_words (row : Vive.Source.Headers.HeaderRow) : Written (lineTokens row.slice) := by
  obtain ⟨bound,ts,h,eq⟩ := (CoreSyntax.physicalLine_iff row.within).mp
    ⟨row.ends.symm,rfl⟩
  change ts.map (Token.text row.slice.str) = lineTokens row.slice at eq
  exact eq ▸ line_words h bound

theorem codeDeclaration_rows (input : Written line.words)
    (read : Vive.Source.Headers.codeDeclaration text c line = .ok (stop,result)) : Raw result.body := by
  unfold Vive.Source.Headers.codeDeclaration at read
  dsimp only at read
  split at read
  · cases read
    exact declaration_raw (form_written input) (by simp [Raw])
  · simp only [pure_bind] at read
    obtain ⟨⟨s,raw⟩,made,h'⟩ := Vive.Core.Result.bind_ok read
    cases h'; exact declaration_raw (form_written input) (fun _ => codeBody_rows (by simp [Raw]) made)

open Vive.Source (codeHeaders FrameInterface Files)
open Vive.Core.Result (bind_ok forIn_inv)

private theorem remapped (e : Option Vive.Surface.Frame.Expansion) (d : Vive.Source.Declaration)
    (ok : Raw d.body) : Raw (e.elim d (Vive.Source.locateDeclaration · d)).body := by
  cases e with
  | none => exact ok
  | some img => exact located img ok

private theorem publicWords (row : Vive.Source.Headers.HeaderRow) :
    Written (Vive.Source.catalogWords row.slice) := by
  unfold Vive.Source.catalogWords
  exact fun _ mem => header_words row _ (List.mem_of_mem_drop mem)

theorem codeHeaders_books : Books (codeHeaders file rows needed expansion) := by
  unfold codeHeaders
  dsimp only
  apply Array.foldl_induction (fun _ (s : Vive.Surface.Frame.Codes × Vive.Surface.Frame.ColumnTypes) => Books s.1) init
  intro i codes inv
  generalize rows[i] = row
  dsimp only [Id.run]
  split
  · split <;> exact inv
  split
  · split <;> exact inv
  split <;> try exact inv
  split <;> try exact inv
  split
  · split
    · exact inv.variant _ _
    · exact inv
  split <;> try exact inv
  split <;> try exact inv
  split <;> try exact inv
  rename_i read _ _ _ dec
  refine declared inv ?_ dec
  apply remapped
  refine expandedMembers (annotated (codeDeclaration_rows ?_ read))
  exact publicWords row

private theorem module_books {m : Vive.Source.Module}
    (raw : ∀ d ∈ m.declarations, d.header.words.head? = some "codes" → Raw d.body)
    (read : FrameInterface.ofModule m true = .ok out) : Books out.codes := by
  unfold FrameInterface.ofModule at read
  obtain ⟨⟨_,_,_,_⟩,loop,done⟩ := bind_ok read
  cases done
  rw [← Array.forIn_toList] at loop
  apply forIn_inv loop (fun x => Books x.2.1) init
  intro d mem x b inv run
  dsimp only at run
  split at run
  · cases run; exact inv
  simp only [pure_bind] at run
  split at run
  case' isTrue code =>
    obtain ⟨q,qual,run⟩ := bind_ok run
    obtain ⟨⟨_,_⟩,dec,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    have ok := declared inv (qualify_rows (raw d (by simpa using mem) (by simpa using code)) qual) dec
  all_goals
    simp only [pure_bind, ↓reduceIte] at run
    obtain ⟨proc,_,run⟩ := bind_ok run
    cases proc
    case' some => obtain ⟨_,_,run⟩ := bind_ok run
    all_goals
      obtain ⟨_,_,run⟩ := bind_ok run
      split at run
      · cases run; assumption
      obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      split at run
      · obtain ⟨_,_,run⟩ := bind_ok run
        cases run; apply Books.variant; assumption
      · split at run <;> (try split at run) <;> cases run <;> apply Books.variant <;> assumption

theorem earlyProvider_books {files : Files}
    (raw : ∀ m, files.declaredModule? file = some m →
      ∀ d ∈ m.declarations, d.header.words.head? = some "codes" → Raw d.body) :
    Books (files.earlyProvider file rows needed).codes := by
  unfold Files.earlyProvider
  cases eq : files.declaredModule? file with
  | none => exact codeHeaders_books
  | some m =>
    dsimp only
    cases read : FrameInterface.ofModule m true with
    | error _ => exact init
    | ok _ => exact module_books (raw m eq) read

end ViveProofs.Parser.Family.Lines.Projection
