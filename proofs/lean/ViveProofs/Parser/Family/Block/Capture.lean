-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Body.Rows
import ViveProofs.Parser.Terminal

/-! A static declaration header carries the lexical sites of its
    entire physical group, including a bracketed row list. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame.FamilyBody (group groupEnd group_bounds)
open Grammar.Lexer (Scan lex_ok_iff)

def Scanned (path text : String) (line : Nat) (ts : Array Token) := Scan path (.atPosition line 1) text.toList (.ok ts.toList)

theorem scanned_iff : lex path text line = .ok ts ↔ Scanned path text line ts := lex_ok_iff

theorem Scanned.terminal (h : Scanned path text line ts) : Terminal ts := lex_terminal (scanned_iff.mpr h)

namespace Block

def source (lines : Array String) (start stop : Nat) := String.intercalate "\n" (lines.extract start stop).toList

def Capture (path : String) (lines : Array String) (start : Nat) (ts : Array Token) (first : Nat) :=
  Body.Group lines true start 0 first ∧ Scanned path (source lines start first) (start+1) ts ∧
    (first = lines.size → ts.foldl (fun d t => Vive.Source.Rows.listDepth d t.text) 0 = 0)

theorem capture_iff (live : start < lines.size) :
    Frame.StaticBlock.header path lines start = .ok (ts,first) ↔ Capture path lines start ts first := by
  unfold Frame.StaticBlock.header Capture
  rw [←Body.groupEnd_iff]
  have text : (group lines start true).2 = source lines start (groupEnd lines start 0 true) :=
    Body.group_text live
  have stop : (group lines start true).1 = groupEnd lines start 0 true := rfl
  simp only [bind,Except.bind,pure,Except.pure,text,stop,←scanned_iff]
  cases scan : lex path (source lines start (groupEnd lines start 0 true)) (start+1) with
  | error _ => by_cases same : groupEnd lines start 0 true = first <;> simp_all
  | ok tokens =>
    dsimp only
    split <;> by_cases same : groupEnd lines start 0 true = first <;>
      by_cases equal : tokens = ts <;> simp_all [failAt]

theorem Capture.range (h : Capture path lines start ts first) (live : start < lines.size) :
    start < first ∧ first ≤ lines.size := by
  rw [←Body.groupEnd_iff.mpr h.1]
  exact group_bounds live true

theorem Capture.scan (h : Capture path lines start ts first) (_live : start < lines.size) :
    Scanned path (source lines start first) (start+1) ts := h.2.1

end Block

end ViveProofs.Parser.Family
