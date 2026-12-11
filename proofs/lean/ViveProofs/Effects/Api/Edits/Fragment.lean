-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Authoring.Syntax
import ViveProofs.Grammar.Lexer.Boundary
import ViveProofs.Parser.DefinitionBody

/-! The edit reader validates one function body on the same production token stream
    used by ordinary body parsing. Its extra result classifies the last span
    of the full replacement, including trailing comments. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface Vive.Surface.Authoring
open ViveProofs.Grammar.Lexer

private def marked (path source : String) :=
  Lexer.scanWith source path false (fun i ts => (ts,marker source i)) 0 1 1 #[]

private theorem plain : (marked path source).map Prod.fst = lex path source 1 :=
  map_scan _ _ _ _ _ _ _ _ _

def readBody (path : String) (tokens : Array Token) : Except String Unit := do
  let p : Parse Unit := do discard Vive.Surface.Parser.valueBody; expect "<eof>"
  discard <| Pass.finish p {path, tokens, recordHeads := true}

private theorem reading : fragmentBoundary path source = (do
    let (ts,b) ← marked path source
    readBody path ts
    return b) := rfl

/-- Validation retains the original token stream and every diagnostic. -/
theorem fragment_read : fragment path source = (lex path source 1 >>= readBody path) := by
  unfold fragment
  rw [reading, ←plain]
  cases marked path source with
  | error _ => rfl
  | ok p =>
    obtain ⟨ts,b⟩ := p
    change (do discard (do readBody path ts; return b)) = readBody path ts
    cases readBody path ts <;> rfl

private theorem classified (ok : fragmentBoundary path source = .ok b) : Boundary source.toList b := by
  rw [reading] at ok
  cases eq : marked path source with
  | error _ => rw [eq] at ok; cases ok
  | ok p =>
    obtain ⟨ts,flag⟩ := p
    rw [eq] at ok
    change (do readBody path ts; return flag) = .ok b at ok
    cases read : readBody path ts with
    | error _ => rw [read] at ok; cases ok
    | ok _ =>
      rw [read] at ok
      cases Except.ok.inj ok
      have got := congrArg (Except.map Prod.snd) eq
      simp only [marked,map_scan] at got
      exact scan_boundary (Text.Suffix.start source) got

theorem fragment_iff :
    fragmentBoundary path source = .ok flag ↔
      (lex path source 1 >>= readBody path) = .ok () ∧ Boundary source.toList flag := by
  rw [←fragment_read]
  constructor
  · intro ok
    exact ⟨by unfold fragment; rw [ok]; rfl, classified ok⟩
  · rintro ⟨ok,expected⟩
    cases observed : fragmentBoundary path source with
    | error _ => unfold fragment at ok; rw [observed] at ok; cases ok
    | ok _ => rw [(classified observed).unique expected]

open ViveProofs.Parser

def beginEdit (path : String) (tokens : Array Token) : Cursor := {path,tokens,recordHeads := true}

private theorem edit_body (tokens : lex path source 1 = .ok ts) :
    readBody path ts = .ok () ↔ ∃ body u, AuthoredBody (beginEdit path ts) body u ∧ (token u).text = "<eof>" := by
  let p : Parse Unit := do discard Vive.Surface.Parser.valueBody; expect "<eof>"
  let s := beginEdit path ts
  have h : Ordinary s := Ordinary.ofLex tokens rfl
  have run : readBody path ts = .ok () ↔ ∃ t, Pass.finish p s = .ok ((),t) := by
    change (do discard <| Pass.finish p s) = .ok () ↔ _
    cases Pass.finish p s with
    | error e =>
      change Except.error e = .ok () ↔ _
      simp
    | ok x =>
      obtain ⟨⟨⟩,t⟩ := x
      exact ⟨fun _ => ⟨t,rfl⟩,fun _ => rfl⟩
  rw [run]
  change (∃ t, Pass.finish p s = .ok ((),t)) ↔ ∃ body u, AuthoredBody s body u ∧ (token u).text = "<eof>"
  simp [finish_iff,p,reads_bind,definitionBody_iff h,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,u,⟨body,node⟩,last,_⟩; exact ⟨body,u,node,last⟩
  · rintro ⟨body,u,node,last⟩; exact ⟨_,u,⟨body,node⟩,last,rfl⟩

/-- Acceptance is precisely a complete value body on the
    ordinary lexer profile, together with the trailing-span flag. -/
theorem fragment_shape : fragmentBoundary path source = .ok flag ↔
    (∃ ts body u, lex path source 1 = .ok ts ∧ AuthoredBody (beginEdit path ts) body u ∧ (token u).text = "<eof>") ∧
      Boundary source.toList flag := by
  rw [fragment_iff]
  cases read : lex path source 1 <;> simp [bind,Except.bind,read,and_assoc,exists_and_left]
  exact fun _ => edit_body read

end ViveProofs.Effects.Api.Edits
