-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Expressions
import Vive.C.Floating.Control.Model

/-!
# Selecting the active definitions from the IEEE runtime header

The reader removes line splices and comments, then follows the
conditional directives used in the supplied header. Each definition
is recorded at its active branch, and each undefinition removes the
name. The selected ordinary lines and the function-like macros form
the input to the bitcast and square-root readers.

The profile describes predefined compiler features at the first
inclusion. The supplied header must be the one used by the C build.
External includes and the standard preprocessor determine the
surrounding environment. This reader models the header's Boolean
conditions and the declarations that implement its helpers.
-/

namespace Vive.C.Floating.Header

open Scalar (Token Tokens)

structure Profile where
  clang : Bool := false
  gnu : Bool := false
  builtinQuery : Bool := false
  bitCast : Bool := false
  elementSqrt : Bool := false
  noErrno : Bool := false
  fastMath : Bool := false
  finiteOnly : Option Bool := none
  target : Control.Target := .other
  deriving Repr

abbrev Defines := List (String × String)

private def Profile.predefined (p : Profile) : Defines :=
  let flags := [("__clang__", p.clang), ("__GNUC__", p.gnu), ("__has_builtin", p.builtinQuery),
    ("__NO_MATH_ERRNO__", p.noErrno), ("__FAST_MATH__", p.fastMath)]
  let present := p.target.defines ++ (flags.filter Prod.snd).map (fun (name, _) => (name, "1"))
  match p.finiteOnly with
  | none => present
  | some val => ("__FINITE_MATH_ONLY__", if val then "1" else "0") :: present

private def Profile.builtin (p : Profile) : String → Bool
  | "__builtin_bit_cast" => p.bitCast
  | "__builtin_elementwise_sqrt" => p.elementSqrt
  | _ => false

private inductive Mode where
  | code | line | block | quote (delim : Char)

private def strip : List Char → Mode → List Char → Option (List Char)
  | [], .code, acc | [], .line, acc => some acc.reverse
  | [], _, _ => none
  | '/' :: '*' :: rest, .code, acc => strip rest .block (' ' :: acc)
  | '/' :: '/' :: rest, .code, acc => strip rest .line (' ' :: acc)
  | c :: rest, .code, acc => strip rest (if c == '"' || c == '\'' then .quote c else .code) (c :: acc)
  | '\n' :: rest, .line, acc => strip rest .code ('\n' :: acc)
  | _ :: rest, .line, acc => strip rest .line acc
  | '*' :: '/' :: rest, .block, acc => strip rest .code acc
  | '\n' :: rest, .block, acc => strip rest .block ('\n' :: acc)
  | _ :: rest, .block, acc => strip rest .block acc
  | '\\' :: c :: rest, .quote q, acc => strip rest (.quote q) (c :: '\\' :: acc)
  | '\n' :: _, .quote _, _ => none
  | c :: rest, .quote q, acc => strip rest (if c == q then .code else .quote q) (c :: acc)

private def bit (v : Bool) : Token := .number (if v then 1 else 0)

private def conditions (p : Profile) (defs : Defines) : Tokens → Option Tokens
  | [] => some []
  | .name "defined" :: .symbol "(" :: .name key :: .symbol ")" :: ts
  | .name "defined" :: .name key :: ts => do return bit (defs.lookup key).isSome :: (← conditions p defs ts)
  | .name "__has_builtin" :: .symbol "(" :: .name key :: .symbol ")" :: ts => do
    guard p.builtinQuery
    return bit (p.builtin key) :: (← conditions p defs ts)
  | .name key :: .symbol ">=" :: .number limit :: ts => do
    let n ← ((defs.lookup key).getD "0").trim.toNat?
    return bit (decide (limit ≤ n)) :: (← conditions p defs ts)
  | .name key :: ts => do
    let n ← ((defs.lookup key).getD "0").trim.toNat?
    return bit (n != 0) :: (← conditions p defs ts)
  | .number n :: ts => do return bit (n != 0) :: (← conditions p defs ts)
  | .symbol s :: ts => do
    guard (["(", ")", "&&", "||", "!"].contains s)
    return .symbol s :: (← conditions p defs ts)
  | _ => none

private def test (p : Profile) (defs : Defines) (expr : String) : Option Bool := do
  let ts ← conditions p defs (← Scalar.Lexer.tokenize expr)
  let (e, []) ← Scalar.Parser.expression {} ts | none
  return (← e.eval (fun _ => none)).val != 0

private structure Branch where
  outer : Bool
  taken : Bool
  active : Bool
  last : Bool := false

structure Source where
  macros : List (String × String)
  lines : List String
  names : List String
  includes : List (String × Defines) := []

private structure Scan where
  defs : Defines
  names : List String := []
  linesRev : List String := []
  branches : List Branch := []
  includes : List (String × Defines) := []

private def Scan.active (s : Scan) := (s.branches.head?.map Branch.active).getD true

private def identifier (s : String) : String × String :=
  let name := s.takeWhile (fun c => c.isAlpha || c.isDigit || c == '_')
  (name, s.drop name.length)

private def Scan.open (s : Scan) (take : Bool) : Scan :=
  { s with branches := {outer := s.active, taken := take, active := s.active && take} :: s.branches }

private def Scan.line (s : Scan) (line : String) : Option Scan := do
  let (mark, tail) := identifier line
  let decl ← if mark == "VV_IEEE_BITCAST" then do
    let body ← s.defs.lookup mark
    guard (body.trim == "static inline" || body.trim == "static inline __attribute__((always_inline))")
    pure ("static inline" ++ tail)
  else pure line
  return { s with linesRev := decl :: s.linesRev }

private def Scan.step (p : Profile) (s : Scan) (text : String) : Option Scan := do
  let line := text.trim
  if !line.startsWith "#" then
    if !s.active || line.isEmpty then return s
    return ← s.line line
  let (directive, tail) := identifier (line.drop 1).trimLeft
  let arg := tail.trim
  match directive with
  | "if" =>
    let take ← if s.active then test p s.defs arg else some false
    return s.open take
  | "ifdef" => return s.open (s.defs.lookup arg).isSome
  | "ifndef" => return s.open (s.defs.lookup arg).isNone
  | "elif" | "else" =>
    let b :: rest := s.branches | none
    guard (!b.last)
    let last := directive == "else"
    let take ← if !b.outer || b.taken then some false else if last then some true else test p s.defs arg
    return { s with branches := ⟨b.outer, b.taken || take, take, last⟩ :: rest }
  | "endif" =>
    let _ :: rest := s.branches | none
    return { s with branches := rest }
  | _ =>
    if !s.active then return s
    match directive with
    | "define" =>
      let (key, expansion) := identifier arg
      return { s with defs := (key, expansion) :: s.defs, names := key :: s.names }
    | "undef" => return { s with defs := s.defs.filter (·.1 != arg) }
    | "include" => return {s with includes := (arg, s.defs) :: s.includes}
    | _ => none

/-- Process a header with the definitions active at its inclusion site. -/
def selectFrom (p : Profile) (defines : Defines) (header : String) : Option Source := do
  let unspliced := (header.replace "\r\n" "\n").replace "\\\n" ""
  let lines := (String.mk (← strip unspliced.toList .code [])).splitOn "\n"
  let s ← lines.foldlM (Scan.step p) { defs := defines, names := defines.map Prod.fst }
  guard s.branches.isEmpty
  return ⟨s.defs, s.linesRev.reverse, s.names, s.includes.reverse⟩

def select (p : Profile) (header : String) : Option Source := selectFrom p p.predefined header

end Vive.C.Floating.Header
