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

theorem Spelling.part (w : Spelling text tok) : text.toList = (w.rows ++ w.before) ++ (tok.text.toList ++ w.rest) := by
  simpa only [List.append_assoc] using w.exact_

theorem Spelling.aligned (s : Spelling text t) (r : Spelling text u) (eq : s.area.start = r.area.start) :
    s.rows ++ s.before = r.rows ++ r.before ∧ t.text.toList ++ s.rest = u.text.toList ++ r.rest := by
  rw [s.segment,r.segment] at eq
  change point (s.rows ++ s.before) = point (r.rows ++ r.before) at eq
  have byte := congrArg (Document.offset (Document.fileMap text)) eq
  rw [inverted s.part,inverted r.part] at byte
  have left := Suffix.extract (s.part ▸ Suffix.start text)
  have right := Suffix.extract (r.part ▸ Suffix.start text)
  rw [String.Pos.mk.inj byte] at left
  have pre := String.mk.inj (left.symm.trans right)
  exact List.append_inj (s.part.symm.trans r.part) (congrArg List.length pre)

/-- The starting UTF-16 position determines the entire token. -/
theorem Scanned.unique (s : Scanned text t) (r : Scanned text u)
    (eq : s.toSpelling.area.start = r.toSpelling.area.start) : t = u := by
  obtain ⟨pre,tail⟩ := s.toSpelling.aligned r.toSpelling eq
  have best := s.maximal
  unfold CompleteToken at best
  rw [tail] at best
  have copy : t.text = u.text := String.ext (best.unique r.maximal).1
  calc
    t = _ := s.identity
    _ = _ := by rw [pre,copy]
    _ = u := r.identity.symm

end Position

end ViveProofs.Diagnostics.Editor
