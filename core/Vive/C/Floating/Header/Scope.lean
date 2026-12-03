-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Header.Source
import Vive.C.Scalar.Function
import Vive.C.TranslationUnit

/-!
# Strict arithmetic scope requested in a C translation unit

The header reader extracts the active enter and leave pragmas for
Clang, GNU C or a standard C compiler. The matching profile requests
floating environment access or rounding-sensitive evaluation, and
disables contraction for primitive arithmetic. The translation unit
reader records the include, scope markers and selected definition in
their textual order. Its direct form covers unconditionally emitted
definitions in a single strict scope. The target contract describes
the resulting numerical behavior of the compiled primitives.
-/

namespace Vive.C.Floating.Header

structure Pragmas where
  enter : List String
  leave : List String
  deriving Repr, DecidableEq

private def commands (text : String) : Option (List String) := do
  let "" :: parts := text.trim.splitOn "_Pragma" | none
  parts.mapM fun part => do
    let body := part.trim
    guard (body.startsWith "(\"" && body.endsWith "\")")
    return ((body.drop 2).dropRight 2).replace "\\\"" "\""

def Source.pragmas (src : Source) : Option Pragmas := do
  let enter ← src.macros.lookup "VV_IEEE_STRICT_BEGIN"
  let leave ← src.macros.lookup "VV_IEEE_STRICT_END"
  return ⟨← commands enter, ← commands leave⟩

def Profile.controls (profile : Profile) : Pragmas :=
  let strict := ["STDC FENV_ACCESS ON", "STDC FP_CONTRACT OFF"]
  if profile.clang then
    ⟨"float_control(precise,on,push)" :: strict, ["STDC FENV_ACCESS OFF", "float_control(pop)"]⟩
  else if profile.gnu then
    ⟨["GCC push_options", "GCC optimize (\"no-fast-math\",\"rounding-math\",\"fp-contract=off\")"],
     ["GCC pop_options"]⟩
  else ⟨strict, ["STDC FENV_ACCESS DEFAULT", "STDC FP_CONTRACT DEFAULT"]⟩

inductive Boundary where
  | include_ | header | enter | body | leave | unknown
  deriving Repr, DecidableEq

private def boundary? (line : String) : Option Boundary :=
  match line.trim with
  | "#include \"ieee.h\"" => some .header
  | "VV_IEEE_STRICT_BEGIN" => some .enter
  | "VV_IEEE_STRICT_END" => some .leave
  | text =>
    let affected := ["_Pragma", "VV_IEEE_STRICT_", "VV_IEEE_NATIVE_", "VV_IEEE_CONTRACT_"]
    if (text.startsWith "#include <" && text.endsWith ">") || (text.startsWith "#include \"" && text.endsWith "\"") then some .include_
    else if text.startsWith "#" || affected.any (fun s => (text.splitOn s).length > 1) then some .unknown else none

/-- Conditional inlining and target-clone annotation blocks have
    no IEEE scope directives. Their conditions and attribute text
    are checked by the same grammar as the function parser. -/
private def events : List String → List Boundary
  | [] => []
  | condition :: annotation :: "#endif" :: rest =>
    if (Scalar.Lexer.attribute? condition annotation).isSome then events rest
    else (boundary? condition).toList ++ events (annotation :: "#endif" :: rest)
  | line :: rest => (boundary? line).toList ++ events rest

def boundaries (unit : TranslationUnit) (definition : String) : List Boundary :=
  (unit.declarations ++ unit.definitions).flatMap fun piece =>
    let markers := events (piece.splitOn "\n")
    if piece = definition then .body :: markers else markers

/-- External includes precede the IEEE header. Its include guard permits
    repeated inclusion before opening the strict scope. -/
abbrev Scoped (unit : TranslationUnit) (definition : String) :=
  let marks := (boundaries unit definition).dropWhile (· == .include_)
  marks.head? = some .header ∧ marks.dropWhile (· == .header) = [.enter, .body, .leave]

end Vive.C.Floating.Header
