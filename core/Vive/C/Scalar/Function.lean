-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Parser

/-! Shared syntax of scalar function definitions. The attribute grammar
    admits the compiler's target clone and inlining annotations. The
    scalar model evaluates the body of the definition. It assumes the
    compiler preserves its semantics when it applies either attribute. -/
namespace Vive.C.Scalar

structure Variable where
  ty : CType
  name : String
  pointer : Bool := false
  deriving DecidableEq, Repr

def Variable.place (v : Variable) : Place :=
  if v.pointer then .deref (.name v.name) else .name v.name

private def clones := "defined(VIVE_TARGET_CLONES) && !defined(VIVE_DISABLE_ASM)"
private def inlineCondition := "(defined(__GNUC__) || defined(__clang__)) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)"

inductive Attribute where
  | clone
  | inline_
  deriving DecidableEq

/-- Recognized directives for a conditional function annotation. -/
def Lexer.attribute? (condition annotation : String) : Option Attribute := do
  match annotation with
  | "__attribute__((target_clones(VIVE_TARGET_CLONES, \"default\")))" =>
    guard (condition == "#if " ++ clones)
    return .clone
  | "__attribute__((always_inline))" =>
    let opt := "#if " ++ inlineCondition
    guard (condition == opt || condition == opt ++ " && " ++ clones)
    return .inline_
  | _ => none

private def unrollHint :=
  "\n#if defined(__clang__) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)\n#pragma clang loop unroll(enable)\n#endif\nfor (;;) {"

/-- Read the tokens of one function. The conditional group may decorate
    the declaration or give an unrolling hint for an infinite loop. -/
def Lexer.functionTokens (source : String) : Option Tokens :=
  let source := if source.contains '#' then source.replace unrollHint "\nfor (;;) {" else source
  match source.splitOn "\n" with
  | "static inline" :: condition :: annotation :: "#endif" :: rest => do
    guard (attribute? condition annotation == some .inline_)
    tokenize ("static inline\n" ++ String.intercalate "\n" rest)
  | condition :: annotation :: "#endif" :: rest => do
    guard (attribute? condition annotation == some .clone)
    tokenize (String.intercalate "\n" rest)
  | _ => tokenize source

namespace Parser

inductive PointerForm where
  | valueOnly | restricted | ordinary
  deriving DecidableEq

private def variable? (form : PointerForm) : Tokens → Option (Variable × Tokens)
  | .name ty :: rest => do
    let t ← CType.parse? ty
    let (pointer, tail) := match form, rest with
      | .restricted, .symbol "*" :: .name "restrict" :: tail
      | .restricted, .symbol "*" :: .name "VV_RESTRICT" :: tail => (true, tail)
      | .ordinary, .symbol "*" :: tail => (true, tail)
      | _, _ => (false, rest)
    let .name id :: tail := tail | none
    guard (Lexer.identifier id)
    return (⟨t, id, pointer⟩, tail)
  | _ => none

private def parameters (form : PointerForm) : Nat → Tokens → Option (List Variable × Tokens)
  | 0, _ => none
  | n+1, ts => do
    let (param, rest) ← variable? form ts
    match rest with
    | .symbol ")" :: tail => return ([param], tail)
    | .symbol "," :: tail =>
      let (params, tail) ← parameters form n tail
      return (param :: params, tail)
    | _ => none

/-- Parse the name and parameters after the storage class. -/
def functionHead (form : PointerForm) : Tokens → Option (String × List Variable × Tokens)
  | .name id :: .symbol "(" :: rest => do
    guard (Lexer.identifier id)
    if let .name "void" :: .symbol ")" :: tail := rest then return (id, [], tail)
    let (params, tail) ← parameters form rest.length rest
    return (id, params, tail)
  | _ => none

def boolSignature (form : PointerForm) : Tokens → Option (String × List Variable × Tokens)
  | .name "bool" :: rest => functionHead form rest
  | _ => none

private def locals : Nat → Tokens → List Variable × Tokens
  | 0, ts => ([], ts)
  | n+1, ts =>
    match variable? .valueOnly ts with
    | some (v, .symbol ";" :: tail) =>
      let (decls, tail) := locals n tail
      (v :: decls, tail)
    | _ => ([], ts)

def localDecls (ts : Tokens) := locals ts.length ts

end Parser
end Vive.C.Scalar
