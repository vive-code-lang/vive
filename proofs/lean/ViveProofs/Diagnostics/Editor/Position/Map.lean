-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Document
import ViveProofs.CoreSyntax.File.Index

/-! The source map contains exactly the LF byte boundaries of its input and the end-of-file sentinel. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

open ViveProofs.CoreSyntax.File (Stream row)
open Vive.Source.Rows (Row)

def breaks : Nat → List Char → List String.Pos
  | _, [] => []
  | pos, c::cs =>
    if c = '\n' then ⟨pos+1⟩ :: breaks (pos+1) cs else breaks (pos+c.utf8Size) cs

def indexed (text : String) := (⟨0⟩ :: breaks 0 text.toList) ++ [text.endPos]

theorem advance {front : List Char} (plain : '\n' ∉ front) (pos : Nat) (tail : List Char) :
    breaks pos (front ++ tail) = breaks (pos + width front) tail := by
  induction front generalizing pos with
  | nil => simp
  | cons c cs ih =>
    simp only [List.mem_cons,not_or] at plain
    rw [List.cons_append,breaks,if_neg (Ne.symm plain.1),ih plain.2]
    simp [Nat.add_assoc]

private theorem empty {front : List Char} (plain : '\n' ∉ front) (pos : Nat) : breaks pos front = [] := by
  simpa [breaks] using advance plain pos []

private theorem rows (h : Stream text c chars rs end_) (source : Suffix text c.byte chars) :
    rs.filterMap Document.nextLine = breaks c.byte chars := by
  induction h with
  | done => rfl
  | @last part cursor _ plain =>
    have e : ¬(row text cursor part).slice.stopPos < (row text cursor part).slice.str.endPos := by
      change ¬cursor.byte + width part < text.utf8ByteSize
      rw [source.size];omega
    rw [empty plain]
    simp [Document.nextLine,e]
  | @more part cursor tail lines stop plain _ ih =>
    have e : (row text cursor part).slice.stopPos < (row text cursor part).slice.str.endPos := by
      change cursor.byte + width part < text.utf8ByteSize
      rw [source.size,Text.width_append,Text.width_cons]
      change cursor.byte + width part < cursor.byte + (width part + (1 + width tail))
      omega
    have tail_ := ih source.advance.tail
    have chose : Document.nextLine (row text cursor part) = some ⟨cursor.byte + width part + 1⟩ := by
      unfold Document.nextLine
      rw [if_pos e]
      rfl
    rw [List.filterMap_cons,chose,advance plain,breaks,if_pos rfl]
    simp only [row,Row.after] at tail_
    rw [tail_]

theorem fileMap (text : String) : (Document.fileMap text).positions.toList = indexed text := by
  obtain ⟨rs,stop,stream⟩ := CoreSyntax.File.Document.exists text
  have h := stream.trace.collectWith Document.nextLine #[0]
  have raw := rows stream (Suffix.start text)
  simp [Document.fileMap,h,raw,indexed]

theorem doc (path text : String) :
    (Document.parse path text).path = path ∧ (Document.parse path text).map = Document.fileMap text := by
  simp only [Document.parse,Id.run,pure,bind,Id.instMonad]
  split <;> exact ⟨rfl,rfl⟩

theorem source (path text : String) : (Document.parse path text).map.source = text := by rw [(doc ..).2];rfl

theorem table (path text : String) : (Document.parse path text).map.positions.toList = indexed text := by
  rw [(doc ..).2,fileMap]

end Position

end ViveProofs.Diagnostics.Editor
