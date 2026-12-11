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

/-- Read the source of one function. The conditional group may decorate
    the declaration or give an unrolling hint for an infinite loop. -/
def Lexer.functionSource (source : String) : Option String :=
  let source := if source.contains '#' then source.trimLeft.replace unrollHint "\nfor (;;) {" else source
  match source.splitOn "\n" with
  | condition :: attr@"__attribute__((target_clones(VIVE_TARGET_CLONES, \"default\")))" :: "#endif" :: rest => do
    guard (attribute? condition attr == some .clone)
    some (String.intercalate "\n" rest)
  | "static inline" :: condition :: attr@"__attribute__((always_inline))" :: "#endif" :: rest => do
    guard (attribute? condition attr == some .inline_)
    some ("static inline\n" ++ String.intercalate "\n" rest)
  | _ => some source

def Lexer.functionTokens (source : String) : Option Tokens := (functionSource source).bind tokenize

namespace Parser

inductive PointerForm where
  | valueOnly | restricted | ordinary
  deriving DecidableEq

def variable? (form : PointerForm) : Tokens → Option (Variable × Tokens)
  | .name ty :: rest => do
    let t ← CType.parse? ty
    let (pointer, tail) := match form, rest with
      | .restricted, .symbol "*" :: .name "restrict" :: tail
      | .restricted, .symbol "*" :: .name "VV_RESTRICT" :: tail => (true, tail)
      | .restricted, .symbol "*" :: tail | .ordinary, .symbol "*" :: tail => (true, tail)
      | _, _ => (false, rest)
    let .name id :: tail := tail | none
    guard (Lexer.identifier id)
    return (⟨t, id, pointer⟩, tail)
  | _ => none

def parametersWith (read : Tokens → Option (α × Tokens)) (ts : Tokens) : Option (List α × Tokens) :=
  go (.length ts) ts
where
  go : Fuel → Tokens → Option (List α × Tokens)
    | .done, _ => none
    | .more next, ts => do
      let (param, rest) ← read ts
      match rest with
      | .symbol ")" :: tail => return ([param], tail)
      | .symbol "," :: tail =>
        let (params, tail) ← go (next ()) tail
        return (param :: params, tail)
      | _ => none

/-- Calls can have an empty argument list. Function definitions spell it `void`. -/
def argumentsWith (read : Tokens → Option (α × Tokens)) : Tokens → Option (List α × Tokens)
  | .symbol ")" :: rest => some ([],rest)
  | ts => parametersWith read ts

/-- Parse the name and parameters after the storage class. -/
def functionHeadWith {α : Type} (read : Tokens → Option (α × Tokens)) : Tokens → Option (String × List α × Tokens)
  | .name id :: .symbol "(" :: rest => do
    guard (Lexer.identifier id)
    if let .name "void" :: .symbol ")" :: tail := rest then return (id, [], tail)
    let (params, tail) ← parametersWith read rest
    return (id, params, tail)
  | _ => none

def functionHead (form : PointerForm) := functionHeadWith (variable? form)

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
