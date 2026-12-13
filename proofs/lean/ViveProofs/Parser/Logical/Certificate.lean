-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Logical.Syntax

/-! Certificates for standalone logical value expressions. These
    routines discharge the explicit lexical premises of the proof
    and use the production parser to obtain the AST. A successful
    certificate includes its complete source and EBNF derivations. -/
namespace ViveProofs.Parser.Logical
open Vive.Surface
open Grammar (Rules)
open Grammar.Lexical (vocabulary)

structure Schema (g : Rules) : Prop where
  forms : Grammar.Angles.Supplies g shapes
  arguments : Applications.ArgumentForms g

def schema (g : Rules) : Except String (PLift (Schema g)) := do
  let forms ← Grammar.Angles.supply g shapes
  let args ← Applications.argumentForms g
  return ⟨⟨forms.down,args.down⟩⟩

private def acceptable (s : Cursor) (t : Token) : Bool :=
  (!s.acceptsName t.text || vocabulary.token "CORE-NAME" t) &&
  (!Vive.Core.ByteLiterals.quoted t.text || vocabulary.token "BYTE-STRING" t) &&
  (t.text != "spawn" || s.hasPlace t.text)

private theorem acceptable_cases (h : acceptable s t) :
    (Named s t.text → vocabulary.token "CORE-NAME" t) ∧
    (Vive.Core.ByteLiterals.quoted t.text → vocabulary.token "BYTE-STRING" t) ∧
    (t.text = "spawn" → s.hasPlace t.text) := by
  simp [acceptable] at h
  obtain ⟨⟨name,quote⟩,spawn⟩ := h
  constructor
  · intro id
    rcases name with no | ok
    · simp [acceptsName_iff.mpr id] at no
    · exact ok
  constructor
  · intro q
    exact quote.resolve_left (by simp [q])
  · intro kw
    exact spawn.resolve_left (by simp [kw])

private def adjacent (a b : Token) :=
  !["<",","].contains a.text || ![",",">",">>"].contains b.text

private def delimited : List Token → Bool
  | x :: y :: rest => adjacent x y && delimited (y :: rest)
  | _ => true

private theorem delimited_tail (x) (rest) (h : delimited (x :: rest)) : delimited rest := by
  cases rest with
  | nil => rfl
  | cons a t => exact (Bool.and_eq_true_iff.mp h).2

private theorem pair (pre post : List Token) (h : delimited (pre ++ [a,b] ++ post)) : adjacent a b := by
  induction pre with
  | nil => exact (Bool.and_eq_true_iff.mp h).1
  | cons x xs ih => exact ih (delimited_tail x _ h)

private theorem separate (h : delimited xs) : Applications.Separated xs := by
  rintro a b ⟨pre,post,rfl⟩ prev
  have next := pair pre post h
  simpa [adjacent,prev] using next

private def eligible (s : Cursor) : Bool :=
  s.tokens.toList.all (acceptable s) && delimited s.tokens.toList

private theorem eligibility (h : eligible s) : LexicalInput s ∧ NoSpawn s := by
  obtain ⟨classes,bounds⟩ := Bool.and_eq_true_iff.mp h
  have member (t) (mem : t ∈ s.tokens.toList) := acceptable_cases (List.all_eq_true.mp classes t mem)
  exact ⟨⟨fun t mem => (member t mem).1,fun t mem => (member t mem).2.1,separate bounds⟩,
    fun t mem => (member t mem).2.2⟩

def start (path : String) (ts : Array Token) : Cursor := {path,tokens := ts,logicalFrame := true}

structure Certificate (g : Rules) (path text : String) (line : Nat) where
  tokens : Array Token
  scanned : Grammar.Lexer.Scan true path (.atPosition line 1) text.toList (.ok tokens.toList)
  expr : Expr
  stop : Cursor
  read : Pass.finish (expression 1) (start path tokens) = .ok (expr,stop)
  complete : stop.pos + 1 = tokens.size
  tree : Value 1 (start path tokens) expr stop
  grammar : Grammar.Angles.Derives g vocabulary (.ref "logical-value") tokens.toList.dropLast

theorem source_syntax (forms : Schema g) (input : lexMixed path text line = .ok ts)
    (ok : LexicalInput (start path ts)) (place : NoSpawn (start path ts))
    (read : Pass.finish (expression 1) (start path ts) = .ok (expr,stop)) (end_ : stop.pos+1 = ts.size) :
    Grammar.Angles.Derives g vocabulary (.ref "logical-value") ts.toList.dropLast := by
  have r := mixed_syntax (s := start path ts) (m := 1) forms.forms forms.arguments input rfl ok place
    (by decide) (by decide) (finish_iff.mp read)
  have bound : stop.pos ≤ ts.size := by omega
  have full := r.slice bound
  have same : ts.size-1 = stop.pos := by omega
  simpa [start,List.dropLast_eq_take,same] using full

/-- The certificate reuses the result of one production read and
    projects its grammar onto the tokens preceding the final marker. -/
def certify (forms : Schema g) (path text : String) (line : Nat := 1) : Except String (Certificate g path text line) :=
  match input : lexMixed path text line with
  | .error err => .error err
  | .ok ts =>
    let s := start path ts
    match read : Pass.finish (expression 1) s with
    | .error err => .error err
    | .ok (expr,stop) =>
      if full : stop.pos+1 = ts.size then
        if ok : eligible s then
          .ok ⟨ts,Grammar.Lexer.lexMixed_ok_iff.mp input,expr,stop,read,full,
            (lexed_value_iff (s := s) input rfl (by decide) (by decide)).mp read,
            source_syntax forms input (eligibility ok).1 (eligibility ok).2 read full⟩
        else .error "expected physical names, byte literals, separated type arguments and no unshadowed spawn"
      else .error "tokens remain after the logical value"

end ViveProofs.Parser.Logical
