-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Imports
import ViveProofs.Grammar.Lexer.Transition
import ViveProofs.CoreSyntax.File.Cursor

/-! An import can span several physical lines. The exposed line feed at
    depth zero terminates its tokens. Comments and literals advance by
    the full scalar span selected by the lexical grammar. -/
namespace ViveProofs.CoreSyntax.Import
open Vive.Source (FileImport)
open Vive.Source.Rows (Cursor)
open Vive.Surface (Site)
open ViveProofs.Grammar.Lexer
open ViveProofs.Text (Suffix width)

def nesting (depth : Nat) (word : Option String) :=
  word.elim depth fun w => Vive.Surface.Frame.Logical.Rows.depthAfter w depth

def emitted (site : Site) (word : Option String) := (word.map site.token).toList

inductive Tokens : List Char → Site → Nat → List Char → List Char → List Vive.Surface.Token → Prop where
  | end_ : Tokens [] site depth [] [] [site.token "<eof>"]
  | newline : Tokens ('\n'::cs) site 0 [] ('\n'::cs) [site.token "<eof>"]
  | next (open_ : ¬(depth = 0 ∧ c = '\n'))
      (best : Longest ((select true c cs).form true c) (c::cs) piece rest)
      (live : piece ≠ []) (more : Tokens rest (advance site piece)
        (nesting depth ((select true c cs).emitted piece)) pre tail ts) :
      Tokens (c::cs) site depth (piece++pre) tail (emitted site ((select true c cs).emitted piece) ++ ts)

theorem Tokens.span (scan : Tokens chars site depth pre tail ts) :
    chars = pre ++ tail ∧ (tail = [] ∨ tail.head? = some '\n') := by
  induction scan with
  | end_ | newline => simp
  | next _ best _ _ ih => exact ⟨by rw [best.split,ih.1,List.append_assoc],ih.2⟩

def stopAt (pos : Nat) (site : Site) (pre tail : List Char) : Cursor :=
  let last := advance site pre
  if tail = [] ∧ last.column = 1 then ⟨pos + width pre,last.line - 1⟩
    else ⟨pos + width pre + 1,last.line⟩

theorem stopAt_append : stopAt pos site (piece++pre) tail =
    stopAt (pos+width piece) (advance site piece) pre tail := by
  simp [stopAt,Nat.add_assoc]

def Scanned (pos : Nat) (site : Site) (depth : Nat) (chars : List Char) (out : Array Vive.Surface.Token)
    (ts : Array Vive.Surface.Token) (stop : Cursor) :=
  ∃ pre tail words, Tokens chars site depth pre tail words ∧
    ts.toList = out.toList ++ words ∧ stop = stopAt pos site pre tail

private def continue_ (path s : String) (site : Site) (depth : Nat) (out : Array Vive.Surface.Token) :
    Continue (Array Vive.Surface.Token × Cursor) := fun pos line col word =>
  match word with
  | none => FileImport.rowTokens path s pos line col depth out
  | some w => FileImport.rowTokens path s pos line col (Vive.Surface.Frame.Logical.Rows.depthAfter w depth)
      (out.push (site.token w))

theorem scanned (h : Suffix s pos chars) (scan : FileImport.rowTokens path s pos line col depth out = .ok (ts,stop)) :
    Scanned pos (.atPosition line col) depth chars out ts stop := by
  cases chars with
  | nil =>
    rw [FileImport.rowTokens,dif_neg (by rw [h.empty]; omega)] at scan
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj scan)
    exact ⟨_,_,_,.end_,by simp,by simp [stopAt,Site.atPosition]⟩
  | cons c cs =>
    rw [FileImport.rowTokens,dif_pos h.inside,h.getByte] at scan
    simp only [Bool.and_eq_true,beq_iff_eq,lead_eq (c:=c) (d:='\n') (by decide)] at scan
    by_cases e : depth = 0 ∧ c = '\n'
    · obtain ⟨rfl,rfl⟩ := e
      rw [if_pos ⟨rfl,rfl⟩] at scan
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj scan)
      exact ⟨_,_,_,.newline,by simp,by simp [stopAt,Site.atPosition]⟩
    rw [if_neg e] at scan
    let site := Site.atPosition line col
    let k := continue_ path s site depth out
    change Vive.Surface.Lexer.scanStep s path true pos line col _ (fun i => k i.val) = _ at scan
    rcases scanStep_effect (path:=path) (mode:=true) (line:=line) (col:=col) h k with
      ⟨_,fail⟩ | ⟨piece,rest,best,live,eq⟩
    · rw [fail] at scan; cases scan
    rw [eq] at scan
    let after_ := advance site piece
    let word := (select true c cs).emitted piece
    let more := word.elim out fun w => out.push (site.token w)
    have run : FileImport.rowTokens path s (pos+width piece) after_.line after_.column (nesting depth word) more = .ok (ts,stop) := by
      change k _ _ _ word = _ at scan
      cases hit : word <;> simpa only [k,continue_,more,nesting,hit,Option.elim] using scan
    obtain ⟨pre,tail,words,tokens,stored,ended⟩ := scanned (Suffix.advance (best.split ▸ h)) run
    rw [advance_origin] at tokens ended
    refine ⟨_,_,_,.next e best live tokens,?_,by rwa [stopAt_append]⟩
    change ts.toList = out.toList ++ (emitted site word ++ words)
    rw [stored]
    cases hit : word <;> simp [more,hit,emitted,List.append_assoc]
termination_by chars.length
decreasing_by
  have eq := congrArg List.length best.split
  have len := List.length_pos_iff.mpr live
  simp only [List.length_append] at eq
  subst_vars
  omega

theorem Tokens.run (scan : Tokens chars site depth pre tail words) (h : Suffix text pos chars)
    (at_ : site = .atPosition line col) (out : Array Vive.Surface.Token) :
    FileImport.rowTokens path text pos line col depth out =
      .ok ((out.toList ++ words).toArray,stopAt pos site pre tail) := by
  induction scan generalizing pos line col out with
  | end_ =>
    rw [FileImport.rowTokens,dif_neg (by rw [h.empty]; omega)]
    simp [at_,stopAt,Site.atPosition]
    exact Array.ext' (by simp)
  | newline =>
    rw [FileImport.rowTokens,dif_pos h.inside,h.getByte]
    simp only [Bool.and_eq_true,beq_iff_eq,lead_eq (c:='\n') (d:='\n') (by decide)]
    simp [at_,stopAt,Site.atPosition]
    exact Array.ext' (by simp)
  | @next depth c cs piece rest site pre tail ts open_ best _ _ ih =>
    subst site
    rw [FileImport.rowTokens,dif_pos h.inside,h.getByte]
    simp only [Bool.and_eq_true,beq_iff_eq,lead_eq (c:=c) (d:='\n') (by decide),if_neg open_]
    let site := Site.atPosition line col
    let k := continue_ path text site depth out
    change Vive.Surface.Lexer.scanStep text path true pos line col _ (fun i => k i.val) = _
    rcases scanStep_effect (path:=path) (mode:=true) (line:=line) (col:=col) h k with
      ⟨miss,_⟩ | ⟨_,_,next_,_,eq⟩
    · exact (best.exists miss).elim
    obtain ⟨rfl,rfl⟩ := best.unique next_
    rw [eq,stopAt_append]
    let word := (select true c cs).emitted piece
    let more := word.elim out fun w => out.push (site.token w)
    have run := ih (Suffix.advance (best.split ▸ h)) (advance_origin line col piece).symm more
    change k _ _ _ word = .ok ((out.toList ++ (emitted site word ++ ts)).toArray,_)
    cases hit : word <;> simpa [k,continue_,more,word,site,emitted,nesting,hit,List.append_assoc] using run

theorem rowTokens_iff (h : Suffix text pos chars) :
    FileImport.rowTokens path text pos line col depth out = .ok (ts,stop) ↔
      Scanned pos (.atPosition line col) depth chars out ts stop := by
  refine ⟨scanned h,?_⟩
  rintro ⟨pre,tail,words,tokens,eq,rfl⟩
  rw [tokens.run h rfl out,←eq,Array.toArray_toList]

private theorem single (h : '\n' ∉ xs) : SingleLine xs := fun _ mem eq => h (eq ▸ mem)

/-- Beginning at the first scalar of a physical line, the scanner
    resumes at the end of that line or a later physical line. -/
private theorem cursor (h : Suffix text pos (pre ++ tail)) (live : pre ++ tail ≠ [])
    (closed : tail = [] ∨ tail.head? = some '\n')
    (first : File.CursorAt text ⟨Vive.Source.lineEnd text pos+1,line⟩) :
    File.CursorAt text (stopAt pos (.atPosition line 1) pre tail) := by
  obtain ⟨part,next,eq,no,lf⟩ := Unicode.FirstLine.exists pre
  cases next with
  | nil =>
    rw [List.append_nil] at eq
    subst part
    have bound := (Unicode.FirstLine.boundary ⟨rfl,no,closed⟩ h)
    have same := (lineEnd_iff (Nat.le_trans bound.ordered bound.valid)).mpr bound
    rw [same] at first
    have nonempty : ¬(tail = [] ∧ 1+pre.length = 1) := by
      rintro ⟨rfl,zero⟩
      have : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [this] at live
    unfold stopAt
    rw [advance_same _ _ (single no)]
    exact if_neg nonempty ▸ first
  | cons c cs =>
    have newline : c = '\n' := by simpa using lf
    subst c
    have shorter : cs.length < pre.length := by rw [eq]; simp; omega
    rw [eq,List.append_assoc,List.cons_append] at h
    have sub := h.advance.tail
    have bound := Unicode.FirstLine.boundary ⟨rfl,no,.inr rfl⟩ h
    rw [(lineEnd_iff (Nat.le_trans bound.ordered bound.valid)).mpr bound] at first
    rw [eq,stopAt_append,advance_same _ _ (single no),show '\n'::cs = ['\n']++cs from rfl,stopAt_append]
    change File.CursorAt text (stopAt (pos+width part+1) (.atPosition (line+1) 1) cs tail)
    by_cases more : cs++tail = []
    · obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp more
      simpa [stopAt,Site.atPosition] using first
    exact cursor sub more closed (first.next (File.start_lt sub more))
termination_by pre.length

theorem Scanned.resume (scan : Scanned r.slice.startPos.byteIdx (.atPosition r.number 1) depth chars out ts stop)
    (suffix : Suffix text r.slice.startPos.byteIdx chars)
    (pos : File.Authored text r) (src : File.CursorAt text r.after) :
    File.CursorAt text (r.after.advance (r.after.extent stop)) := by
  obtain ⟨pre,tail,_,tokens,_,rfl⟩ := scan
  obtain ⟨rfl,closed⟩ := tokens.span
  by_cases empty : pre++tail = []
  · obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp empty
    have ord := pos.boundary.ordered
    have bytes : r.slice.startPos.byteIdx - (r.slice.stopPos.byteIdx+1) = 0 := by omega
    have lines : r.number - 1 - r.number = 0 := by omega
    simpa [stopAt,Site.atPosition,Cursor.advance,Cursor.extent,Vive.Source.Rows.Row.after,bytes,lines] using src
  apply src.advance_to
  apply cursor suffix empty closed
  have bound := pos.boundary
  rw [(lineEnd_iff (Nat.le_trans bound.ordered bound.valid)).mpr bound]
  exact src

end ViveProofs.CoreSyntax.Import
