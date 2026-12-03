-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Input
import ViveProofs.Diagnostics.Editor.Position.Coordinates

/-! A physical scalar prefix determines its unique protocol position and exact byte offset. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

open Grammar.Lexer (SingleLine)
open Lean.Lsp (Range)

def move (p : Lean.Lsp.Position) (c : Char) : Lean.Lsp.Position :=
  if c = '\n' then ⟨p.line+1,0⟩ else ⟨p.line,p.character+units c⟩

def point (xs : List Char) := xs.foldl move ⟨0,0⟩

private theorem lines (xs : List Char) (p : Lean.Lsp.Position) : (xs.foldl move p).line = p.line + xs.count '\n' := by
  induction xs generalizing p with
  | nil => simp
  | cons c cs ih =>
    by_cases h : c = '\n' <;> simp [ih,move,h,List.count_cons] <;> omega

private theorem single (p : Lean.Lsp.Position) (h : SingleLine xs) :
    xs.foldl move p = ⟨p.line,p.character+width16 xs⟩ := by
  induction xs generalizing p with
  | nil => cases p; rfl
  | cons c cs ih =>
    obtain ⟨ne,rest⟩ := List.forall_mem_cons.mp h
    rw [List.foldl_cons,ih _ rest]
    simp [move,ne,Nat.add_assoc]

private theorem leading (h : Boundary xs) : point xs = ⟨xs.count '\n',0⟩ := by
  rcases h with rfl | ⟨xs,rfl⟩
  · rfl
  · simp [point,move,lines]

theorem row_point (h : Boundary rows) (hl : SingleLine line) :
    point (rows ++ line) = ⟨rows.count '\n',width16 line⟩ := by
  unfold point
  rw [List.foldl_append,single _ hl]
  change Lean.Lsp.Position.mk (point rows).line ((point rows).character + _) = _
  simp only [leading h,Nat.zero_add]

/-- Invert a position measured independently by counting line feeds
    and UTF-16 units in the original scalar prefix. -/
theorem inverted (origin : text.toList = prefix_ ++ rest) :
    Document.offset (Document.fileMap text) (point prefix_) = ⟨width prefix_⟩ := by
  obtain ⟨rows,line,bound,same,rfl⟩ := parts prefix_
  rw [row_point bound same]
  exact offset_in bound origin

def segment (before value : List Char) : Range := ⟨point before,point (before ++ value)⟩

theorem extract {text : String} (origin : text.toList = before ++ xs ++ after_) :
    text.extract (Document.offset (Document.fileMap text) (point before))
      (Document.offset (Document.fileMap text) (point (before ++ xs))) = String.mk xs := by
  have head : text.toList = before ++ (xs ++ after_) := by simpa only [List.append_assoc] using origin
  rw [inverted head,inverted origin,ViveProofs.Text.width_append]
  exact Suffix.extract (ys := after_) ⟨before,String.ext head,rfl⟩

theorem Spelling.segment (src : Spelling text t) : src.area = Position.segment (src.rows ++ src.before) t.text.toList := by
  have one : SingleLine (src.before ++ t.text.toList) := List.forall_mem_append.mpr ⟨src.prefix_,src.token⟩
  rw [Position.segment, row_point src.boundary src.prefix_,List.append_assoc,row_point src.boundary one]
  rfl


end Position

end ViveProofs.Diagnostics.Editor
