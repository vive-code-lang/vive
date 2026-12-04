-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Comments.Opener
import ViveProofs.Grammar.Lexer.Transition
import ViveProofs.Text.Window

/-! Inspect one physical row through the first exposed LF. The
    mixed lexer skips quoted and commented delimiters, counts
    hidden line starts and records the ranges of complete block
    comments. A visible closing bracket ends a family table. -/
namespace ViveProofs.CoreSyntax.Comments
open Grammar.Lexer (Category select Longest Missing)
open Text (Suffix width window)
open Vive.Surface.Lexer (LineInfo inspectLine lineInfo opensBlock mayOpenBlock)

private theorem block_iff (h : Suffix s pos (c::cs)) : opensBlock s pos ↔ select true c cs = .block := by
  have pair : opensBlock s pos ↔ c = '/' ∧ cs.head? = some '*' := pair_at h
  rw [pair]
  by_cases block : c = '/' ∧ cs.head? = some '*'
  · simp [block.1,block.2,select]
  · simp only [block,select,↓reduceIte]
    grind

def included (info : LineInfo) (pos : Nat) (kind : Category) (piece : List Char) : LineInfo :=
  { count := info.count + piece.count '\n'
    visible := info.visible || (kind.emitted piece).isSome
    closesTable := info.closesTable || kind.emitted piece == some "]"
    blocks := if kind = .block then info.blocks.push ⟨pos,pos+width piece⟩ else info.blocks }

inductive Inspection : List Char → Nat → LineInfo → Option LineInfo → Prop
  | eof : Inspection [] pos info (some info)
  | lf : Inspection ('\n'::tail) pos info (some info)
  | fail (other : c ≠ '\n') (miss : Missing ((select true c cs).form true c) (c::cs)) : Inspection (c::cs) pos info none
  | more (other : c ≠ '\n') (best : Longest ((select true c cs).form true c) (c::cs) piece rest)
      (live : piece ≠ []) (next_ : Inspection rest (pos+width piece) (included info pos (select true c cs) piece) result) :
      Inspection (c::cs) pos info result

theorem Inspection.unique (x : Inspection src pos info a) (y : Inspection src pos info b) : a = b := by
  induction x generalizing b with
  | eof => cases y; rfl
  | lf => cases y <;> first | rfl | contradiction
  | fail _ miss =>
    cases y with
    | lf => contradiction
    | fail => rfl
    | more _ best => exact (best.exists miss).elim
  | more _ best _ _ ih =>
    cases y with
    | lf => contradiction
    | fail _ miss => exact (best.exists miss).elim
    | more _ picked _ run =>
      obtain ⟨rfl,rfl⟩ := best.unique picked
      exact ih run

private theorem observed (h : Suffix s pos src) (info : LineInfo) (col : Nat) :
    Inspection src pos info (inspectLine s pos col info).toOption := by
  cases src with
  | nil => rw [inspectLine,dif_neg (by rw [h.empty]; omega)]; exact .eof
  | cons c cs =>
    rw [inspectLine,dif_pos h.inside,h.getByte]
    have lf := Grammar.Lexer.lead_eq (c:=c) (d:='\n') (by decide)
    simp only [beq_iff_eq,lf]
    by_cases e : c = '\n'
    · subst c; rw [if_pos rfl]; exact .lf
    rw [if_neg e]
    let k : Grammar.Lexer.Continue LineInfo := fun i l c t => inspectLine s i c (info.add pos i l t (opensBlock s pos))
    rcases Grammar.Lexer.scanStep_effect (path:="") (mode:=true) (line:=info.count) (col:=col) h k with
      ⟨miss,fail⟩ | ⟨piece,rest,best,live,eq⟩
    · rw [fail]; exact .fail e miss
    · rw [eq,Grammar.Lexer.resumed]
      let after := Grammar.Lexer.advance (.atPosition info.count col) piece
      let kind := select true c cs
      have added : info.add pos (pos+width piece) after.line (kind.emitted piece) (opensBlock s pos) =
          included info pos kind piece := by
        simp only [LineInfo.add,included,after,kind,Grammar.Lexer.advance_line,Vive.Surface.Site.atPosition,block_iff h]
      apply Inspection.more e best live
      change Inspection rest _ _ (inspectLine s _ after.column (info.add _ _ after.line _ _)).toOption
      rw [added]
      exact observed (Suffix.advance (best.split ▸ h)) _ _
termination_by src.length
decreasing_by
  have eq := congrArg List.length best.split
  have len := List.length_pos_iff.mpr live
  simp only [List.length_append] at eq
  subst_vars
  omega

theorem inspectLine_iff (h : Suffix s pos src) : (inspectLine s pos col init).toOption = out ↔ Inspection src pos init out :=
  ⟨fun eq => eq ▸ observed h init col,(observed h init col).unique⟩

def Summary (row rest : List Char) (pos : Nat) (table : Bool) (info : LineInfo) :=
  (table = false ∧ ¬Opener row ∧ info = {}) ∨
  ((table = true ∨ Opener row) ∧ ∃ scan, Inspection (row ++ rest) pos {} scan ∧ info = scan.getD {})

theorem lineInfo_iff (h : Suffix s pos (row ++ rest)) : lineInfo (window s pos row) table = info ↔
    Summary row rest pos table info := by
  simp only [lineInfo,Summary,window,←inspectLine_iff (col:=1) h,←mayOpenBlock_iff h]
  cases table <;> cases mayOpenBlock s pos (pos+width row) <;> simp [eq_comm]

end ViveProofs.CoreSyntax.Comments
