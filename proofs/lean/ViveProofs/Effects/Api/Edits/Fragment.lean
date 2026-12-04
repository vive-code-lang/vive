-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Authoring.Syntax
import ViveProofs.Grammar.Lexer.Boundary

/-! The edit reader validates one block on the same production token stream
    used by ordinary body parsing. Its extra result classifies the last span
    of the full replacement, including trailing comments. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface Vive.Surface.Authoring
open ViveProofs.Grammar.Lexer

private def marked (path source : String) :=
  Lexer.scanWith source path false (fun i ts => (ts,marker source i)) 0 1 1 #[]

private theorem plain : (marked path source).map Prod.fst = lex path source 1 :=
  map_scan _ _ _ _ _ _ _ _ _

def readBlock (path : String) (tokens : Array Token) : Except String Unit := do
  let p : Parse Unit := do discard block; expect "<eof>"
  discard <| Pass.finish p {path, tokens, recordHeads := true}

private theorem reading : fragmentBoundary path source = (do
    let (ts,b) ← marked path source
    readBlock path ts
    return b) := rfl

/-- Validation retains the original token stream and every diagnostic. -/
theorem fragment_read : fragment path source = (lex path source 1 >>= readBlock path) := by
  unfold fragment
  rw [reading, ←plain]
  cases marked path source with
  | error _ => rfl
  | ok p =>
    obtain ⟨ts,b⟩ := p
    change (do discard (do readBlock path ts; return b)) = readBlock path ts
    cases readBlock path ts <;> rfl

private theorem classified (ok : fragmentBoundary path source = .ok b) : Boundary source.toList b := by
  rw [reading] at ok
  cases eq : marked path source with
  | error _ => rw [eq] at ok; cases ok
  | ok p =>
    obtain ⟨ts,flag⟩ := p
    rw [eq] at ok
    change (do readBlock path ts; return flag) = .ok b at ok
    cases read : readBlock path ts with
    | error _ => rw [read] at ok; cases ok
    | ok _ =>
      rw [read] at ok
      cases Except.ok.inj ok
      have got := congrArg (Except.map Prod.snd) eq
      simp only [marked,map_scan] at got
      exact scan_boundary (Text.Suffix.start source) got

theorem fragment_iff :
    fragmentBoundary path source = .ok flag ↔
      (lex path source 1 >>= readBlock path) = .ok () ∧ Boundary source.toList flag := by
  rw [←fragment_read]
  constructor
  · intro ok
    exact ⟨by unfold fragment; rw [ok]; rfl, classified ok⟩
  · rintro ⟨ok,expected⟩
    cases observed : fragmentBoundary path source with
    | error _ => unfold fragment at ok; rw [observed] at ok; cases ok
    | ok _ => rw [(classified observed).unique expected]

end ViveProofs.Effects.Api.Edits
