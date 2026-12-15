-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Calls

namespace Vive.C.Destructors
open Scalar (Tokens Actual TokenReader)

structure Call where
  target : String
  arg : Actual
  deriving DecidableEq, Repr

def call (ts : Tokens) : Option (Call × Tokens) := do
  let (name,[arg],.symbol ";" :: rest) ← Scalar.Parser.callHead ts | none
  return (⟨name,arg⟩,rest)

structure Function (A : Type) where
  name : String
  pointee : String
  parameter : String
  body : List A
  deriving DecidableEq, Repr

/-- Read the pointer parameter and the entire destructor body.
    A component supplies its grammar for an individual action. -/
def fromTokens (op : TokenReader A) (tokens : Tokens) : Option (Function A) := do
  let .name "static" :: .name "inline" :: .name "void" :: .name sym :: .symbol "(" :: .name ty :: .symbol "*" ::
      .name arg :: .symbol ")" :: .symbol "{" :: ts := tokens | none
  guard (Scalar.Lexer.identifier sym && Scalar.Lexer.identifier arg)
  let (ops,[.symbol "}"]) := TokenReader.many op ts | none
  return ⟨sym,ty,arg,ops⟩

def readWith (op : TokenReader A) (text : String) := (Scalar.Lexer.tokenize text).bind (fromTokens op)

/-- Single-argument calls in source order. The actual lvalue
    retains its field path and whether its address was taken. -/
def read := readWith call

inductive Sequence (op : TokenReader A) : Tokens → List A → Tokens → Prop where
  | empty : Sequence op ts [] ts
  | more (first : op ts = some (a,tail)) (rest : Sequence op tail xs last) : Sequence op ts (a::xs) last

private theorem ordered (op : TokenReader A) (ts : Tokens) :
    Sequence op ts (TokenReader.many op ts).1 (TokenReader.many op ts).2 := by
  unfold TokenReader.many
  generalize Fuel.length ts = fuel
  induction fuel generalizing ts with
  | done => exact .empty
  | more next ih =>
    cases h : op ts with
    | none => simp only [TokenReader.collect_more,h]; exact .empty
    | some pair =>
      obtain ⟨a,tail⟩ := pair
      simp only [TokenReader.collect_more,h]
      exact .more h (ih () tail)

def Function.header (f : Function A) : Tokens :=
  [.name "static",.name "inline",.name "void",.name f.name,.symbol "(",.name f.pointee,.symbol "*",
   .name f.parameter,.symbol ")",.symbol "{"]

/-- The consumed actions start at the opening brace of the tokenized
    function and end with its closing brace. -/
theorem consumed {op : TokenReader A} (hit : fromTokens op tokens = some f) :
    ∃ rest, tokens = f.header ++ rest ∧ Sequence op rest f.body [.symbol "}"] := by
  unfold fromTokens at hit
  split at hit <;> try contradiction
  rename_i ts
  obtain ⟨_,_,body⟩ := Option.bind_eq_some.mp hit
  split at body <;> try contradiction
  rename_i ops found
  cases Option.some.inj body
  refine ⟨_,rfl,?_⟩
  simpa only [found] using ordered op ts

theorem parsed {op : TokenReader A} (accept : readWith op text = some f) :
    ∃ rest, Scalar.Lexer.tokenize text = some (f.header ++ rest) ∧ Sequence op rest f.body [.symbol "}"] := by
  obtain ⟨_,read,hit⟩ := Option.bind_eq_some.mp accept
  obtain ⟨rest,rfl,parts⟩ := consumed hit
  exact ⟨rest,read,parts⟩

end Vive.C.Destructors
