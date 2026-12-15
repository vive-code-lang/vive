-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Syntax
import Vive.C.Scalar.TokenReader
import Vive.Source.Rows

/-! Shared syntax of scalar function definitions. The attribute grammar
    admits the compiler's target clone and inlining annotations. The
    scalar model evaluates the body of the definition. It assumes the
    compiler preserves its semantics when it applies either attribute. -/
namespace Vive.C.Scalar

private def clones := "defined(VIVE_TARGET_CLONES) && !defined(VIVE_DISABLE_ASM)"
private def optimized := "#if (defined(__GNUC__) || defined(__clang__)) && defined(__OPTIMIZE__)"

inductive Attribute where
  | clone
  | inline_
  deriving DecidableEq

private def Attribute.annotation : Attribute → String
  | .clone => "__attribute__((target_clones(VIVE_TARGET_CLONES, \"default\")))"
  | .inline_ => "__attribute__((always_inline))"

private def Attribute.admits (attr : Attribute) (condition : String) : Bool :=
  match attr with
  | .clone => condition == "#if " ++ clones
  | .inline_ =>
    let speed := optimized ++ " && !defined(__OPTIMIZE_SIZE__)"
    condition == optimized || condition == speed || condition == speed ++ " && " ++ clones

/-- Recognized directives for a conditional function annotation. -/
def Lexer.attribute? (condition annotation : String) : Option Attribute :=
  [Attribute.clone,.inline_].find? fun attr => attr.annotation == annotation && attr.admits condition

private def unroll := "#pragma clang loop unroll(enable)"
private def unrollHint :=
  "\n#if defined(__clang__) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)\n" ++ unroll ++ "\n#endif\nfor (;;) {"

/-- Read the source of one function. The conditional group may decorate
    the declaration or give an unrolling hint for an infinite loop. -/
def Lexer.functionSource (source : String) : Option String := do
  unless source.contains '#' do return source
  let source := source.trimLeft
  let source :=
    if Source.Rows.any source (· == unroll.toSubstring) then source.replace unrollHint "\nfor (;;) {" else source
  let first := Source.Rows.Cursor.row {} source
  let second := first.after.row source
  let third := second.after.row source
  let body := fun (last : Source.Rows.Row) => source.extract ⟨last.after.byte⟩ source.endPos
  if second.slice == Attribute.clone.annotation.toSubstring && third.slice == "#endif".toSubstring then
    guard (Attribute.clone.admits first.slice.toString)
    return body third
  if first.slice == "static inline".toSubstring && third.slice == Attribute.inline_.annotation.toSubstring then
    let last := third.after.row source
    if last.slice == "#endif".toSubstring then
      guard (Attribute.inline_.admits second.slice.toString)
      return "static inline\n" ++ body last
  return source

def Lexer.functionTokens (source : String) : Option Tokens := (functionSource source).bind tokenize

namespace Parser

inductive PointerForm where
  | valueOnly | restricted | ordinary
  deriving DecidableEq

/-- Restricted declarations allow an optional qualifier after the star. -/
def pointer : PointerForm → Tokens → Bool × Tokens
  | .restricted, .symbol "*" :: .name "restrict" :: rest
  | .restricted, .symbol "*" :: .name "VV_RESTRICT" :: rest => (true,rest)
  | .restricted, .symbol "*" :: rest | .ordinary, .symbol "*" :: rest => (true,rest)
  | _, ts => (false,ts)

def declarator (form : PointerForm) : TokenReader (String × Bool) := fun ts => do
  let (ptr,rest) := pointer form ts
  let .name id :: rest := rest | none
  guard (Lexer.identifier id)
  return ((id,ptr),rest)

def variable? (form : PointerForm) : TokenReader Variable
  | .name ty :: rest => do
    let t ← CType.parse? ty
    let ((id,ptr),tail) ← declarator form rest
    return (⟨t,id,ptr⟩,tail)
  | _ => none

/-- Parse the name and parameters after the storage class. -/
def functionHeadWith {α : Type} (read : TokenReader α) : Tokens → Option (String × List α × Tokens)
  | .name id :: .symbol "(" :: rest => do
    guard (Lexer.identifier id)
    let (params, tail) ← TokenReader.formals read rest
    return (id, params, tail)
  | _ => none

def functionHead (form : PointerForm) := functionHeadWith (variable? form)

def boolSignature (form : PointerForm) : Tokens → Option (String × List Variable × Tokens)
  | .name "bool" :: rest => functionHead form rest
  | _ => none

/-- Collect complete external boolean prototypes in source order. A
    caller looking for one symbol can skip unrelated names. -/
def prototypes (key : TokenReader κ) (read : TokenReader α) (text : String)
    (name : String := "") : Array (κ × α) :=
  Source.Rows.collectWith text (fun row => do
    let rest ← row.slice.dropPrefix? "extern bool ".toSubstring
    let _ ← (rest.dropWhile Lexer.spaces).dropPrefix? name.toSubstring
    let (id,.symbol "(" :: args) ← key (← Lexer.tokenize rest.toString) | none
    let (params,[.symbol ";"]) ← read args | none
    return (id,params)) {} #[]

def findPrototype (texts : List String) (symbol : Tokens) (read : TokenReader α) : Option α :=
  let name := if let .name id :: _ := symbol then id else ""
  let key : TokenReader Unit := fun ts => do return ((),← ts.dropPrefix? symbol)
  texts.findSome? fun text => (prototypes key read text name)[0]?.map Prod.snd

/-- Read uninitialized locals up to the first other statement. -/
def localDeclsWith (binding : TokenReader α) := TokenReader.many fun ts => do
  let (v,.symbol ";" :: rest) ← binding ts | none
  return (v,rest)

def localDecls := localDeclsWith (variable? .valueOnly)

/-- The typed declaration grammar for a worker. A mixed worker can
    reuse the same lexer, entry and labeled block reader. -/
structure Declarations (V : Type) where
  signature : Tokens → Option (String × List V × Tokens)
  locals : Tokens → List V × Tokens
  name : V → String

end Parser
end Vive.C.Scalar
