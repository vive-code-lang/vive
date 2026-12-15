-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Bytes
import Vive.C.Service.Profile
import Vive.C.TranslationUnit
import Vive.C.Objects.Headers
import Vive.Source.Delimited

/-! The source texts selected by preprocessing, before interpreting
labels and types. Identical selected inputs share the complete
backend proof, even when different macros select them. -/
namespace Vive.C.Service.Body.Parser
open Scalar (Tokens)

private def quoted (rev : List (Tokens × String)) : List String → Option Tokens
  | [code] => do
    let tail ← Scalar.Lexer.tokenize code
    return rev.foldl (fun acc (xs,field) => xs ++ .symbol field :: acc) tail
  | code::raw::args => do
    let xs ← Scalar.Lexer.tokenize code
    let field := "\"" ++ raw ++ "\""
    -- Only the initializer needs to retain the decoded bytes.
    guard (raw.toNat?.any (toString · == raw) || (foldLiteral (fun _ _ => ()) () field).isSome)
    quoted ((xs,field)::rev) args
  | _ => none

def sourceLines (text : String) : Option (List String) := do
  let hint := "#if defined(__clang__) && __has_attribute(musttail)\n__attribute__((musttail))\n#endif"
  let src ← if text.contains '#' then
      Scalar.Lexer.functionSource (text.replace hint "")
    else pure text
  Preprocessor.sourceLines src

open C.Objects.Declarations in
/-- A checked group contributes its actual typedef. Other lines still
    pass through the ordinary profile preprocessor. -/
private def objectLines (lines : List String) (acc : List String := []) : Option (List String) :=
  match lines with
  | [] => some acc.reverse
  | x :: xs =>
    match _h : group (x :: xs) with
    | none => objectLines xs (x :: acc)
    | some (g,rest) =>
      if (read g).isSome then objectLines rest (g.typedef.reverseAux acc) else none
termination_by lines.length
decreasing_by
  · simp
  · rw [group_spec _h]
    simp [Group.lines]
    omega

private def declarationLines (text : String) : Option (List String) := do
  if !text.contains '#' then return ← sourceLines text
  let lines := text.splitOn "\n"
  sourceLines (String.intercalate "\n" (← objectLines lines))

def fromLines (profile : Profile) (src : Option (List String)) : Option String := do
  let lines ← profile.preprocessLines (← src)
  return String.intercalate "\n" lines

def declaration (profile : Profile) (text : String) : Option String :=
  fromLines profile (declarationLines text)

def original (profile : Profile) (text : String) : Option String :=
  fromLines profile (sourceLines text)

def tokens (raw : String) := quoted [] (Source.splitFields raw '"')

def lex (text : String) (profile : Vive.C.Service.Profile := {}) := (declaration profile text).bind tokens

structure Selection where
  observe : Bool
  declarations : List String
  definitions : List String
  deriving DecidableEq

def select (u : C.TranslationUnit) (profile : Vive.C.Service.Profile) : Selection :=
  ⟨profile.observe,u.declarations.filterMap (declaration profile),u.definitions.filterMap (original profile)⟩

/-- Share source-line preparation while selecting the original declarations
    and definitions separately under each profile. -/
structure Selection.Reader (u : C.TranslationUnit) where
  read : Profile → Selection
  same : ∀ p, read p = select u p

def Selection.prepare (u : C.TranslationUnit) : Selection.Reader u :=
  let declarations := u.declarations.map declarationLines
  let definitions := u.definitions.map sourceLines
  let read (p : Profile) : Selection :=
    ⟨p.observe,declarations.filterMap (fromLines p),definitions.filterMap (fromLines p)⟩
  ⟨read,fun p => by
    dsimp only [read,declarations,definitions,select]
    rw [List.filterMap_map,List.filterMap_map]
    rfl⟩

end Vive.C.Service.Body.Parser
