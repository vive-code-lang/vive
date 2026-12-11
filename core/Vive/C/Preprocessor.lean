-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution
import Vive.C.Scalar.Expressions

/-! Select active declarations and macro definitions at an inclusion
    site in the supplied runtime headers. Conditions cover defined
    names, builtin availability and comparisons of decimal constants.
    Each nested branch contributes at most one active arm. System
    includes and their predefined values are supplied by the target. -/
namespace Vive.C.Preprocessor
open Scalar (Token Tokens)

abbrev Defines := List (String × String)

structure Settings where
  builtin : String → Option Bool
  ordinary : Defines → String → Option String := fun _ line => some line

private inductive Mode where
  | code | slash
  | line | block | star
  | quote (delim : Char) | escape (delim : Char)

private structure Lines where
  row : String := ""
  done : List String := []

@[inline] private def Lines.push (lines : Lines) (c : Char) : Lines :=
  if c == '\n' then { done := lines.row :: lines.done }
  else { lines with row := lines.row.push c }

@[inline] private def ordinary (c : Char) (lines : Lines) : Mode × Lines :=
  if c == '/' then (.slash,lines)
  else (if c == '"' || c == '\'' then .quote c else .code,lines.push c)

/-- Delay each potential delimiter until the next unspliced character. -/
@[inline] private def Mode.take (mode : Mode) (c : Char) (lines : Lines) : Option (Mode × Lines) :=
  match mode with
  | .code => some (ordinary c lines)
  | .slash =>
    if c == '/' then some (.line,lines.push ' ')
    else if c == '*' then some (.block,lines.push ' ')
    else some (ordinary c (lines.push '/'))
  | .line => if c == '\n' then some (.code,lines.push c) else some (.line,lines)
  | .block | .star =>
    if c == '/' && (mode matches .star) then some (.code,lines)
    else if c == '*' then some (.star,lines)
    else some (.block,if c == '\n' then lines.push c else lines)
  | .quote q =>
    if c == '\n' then none
    else some (if c == q then .code else if c == '\\' then .escape q else mode,lines.push c)
  | .escape q => some (.quote q,lines.push c)

/-- Normalize CRLF and remove continuations before passing each character
    to the comment and quote reader. A splice leaves its mode unchanged. -/
private def strip : List Char → Mode → Lines → Option (List String)
  | [],.code,acc | [],.line,acc => some (acc.row :: acc.done).reverse
  | [],.slash,acc => some (acc.row.push '/' :: acc.done).reverse
  | [],_,_ => none
  | '\\' :: '\n' :: rest,mode,acc | '\\' :: '\r' :: '\n' :: rest,mode,acc => strip rest mode acc
  | '\r' :: rest@('\n' :: _),mode,acc => strip rest mode acc
  | c :: rest,mode,acc => do
    let (mode,acc) ← mode.take c acc
    strip rest mode acc

/-- Signed decimal constants have the same value with or without a long
    suffix in a preprocessing condition. Scalar expressions keep their
    own, type-sensitive suffix grammar. -/
def tokenize (expr : String) : Option Tokens :=
  Scalar.Lexer.scan expr.length expr.toList [] fun n chars => do
    let rest := match chars with
      | 'L' :: tail | 'l' :: tail => tail
      | _ => chars
    guard (!rest.head?.any (fun c => Scalar.Lexer.continuesName c || c == '.'))
    return (.number n, rest)

def Defines.decimal (defs : Defines) (key : String) : Option Nat := do
  let some expansion := defs.lookup key | return 0
  let [.number n] ← tokenize expansion | none
  return n

private def bit (v : Bool) : Token := .number (if v then 1 else 0)

def conditions (p : Settings) (defs : Defines) : Tokens → Option Tokens
  | [] => some []
  | .name "defined" :: .symbol "(" :: .name key :: .symbol ")" :: ts
  | .name "defined" :: .name key :: ts => do return bit (defs.lookup key).isSome :: (← conditions p defs ts)
  | .name query :: .symbol "(" :: .name key :: .symbol ")" :: ts => do
    let enabled ← if query == "__has_builtin" then p.builtin key else
      match defs.lookup query with
      | some "(op) __has_builtin(op)" => p.builtin key
      | some "(op) 0" => some false
      | _ => none
    return bit enabled :: (← conditions p defs ts)
  | .name a :: .symbol "==" :: .name b :: ts => do
    let x ← defs.decimal a
    let y ← defs.decimal b
    return bit (x == y) :: (← conditions p defs ts)
  | .name key :: .symbol "==" :: .number value :: ts => do
    let n ← defs.decimal key
    return bit (n == value) :: (← conditions p defs ts)
  | .name key :: .symbol "<" :: .number limit :: ts => do
    let n ← defs.decimal key
    return bit (decide (n < limit)) :: (← conditions p defs ts)
  | .name key :: .symbol ">=" :: .number limit :: ts => do
    let n ← defs.decimal key
    return bit (decide (limit ≤ n)) :: (← conditions p defs ts)
  | .name key :: ts => do
    let n ← defs.decimal key
    return bit (n != 0) :: (← conditions p defs ts)
  | .number n :: ts => do return bit (n != 0) :: (← conditions p defs ts)
  | .symbol s :: ts => do
    guard (["(", ")", "&&", "||", "!"].contains s)
    return .symbol s :: (← conditions p defs ts)
  | _ => none

def test (p : Settings) (defs : Defines) (expr : String) : Option Bool := do
  let ts ← conditions p defs (← tokenize expr)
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

def identifier (s : String) : String × String :=
  let name := s.takeWhile (fun c => c.isAlpha || c.isDigit || c == '_')
  (name, s.drop name.length)

private def Scan.open (s : Scan) (take : Bool) : Scan :=
  { s with branches := {outer := s.active, taken := take, active := s.active && take} :: s.branches }

private def Scan.step (p : Settings) (s : Scan) (text : String) : Option Scan := do
  let line := text.trim
  if !line.startsWith "#" then
    if !s.active || line.isEmpty then return s
    let decl ← p.ordinary s.defs line
    return { s with linesRev := decl :: s.linesRev }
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

/-- Preserve the physical newlines outside continuations, even inside
    block comments. The last line may be empty. -/
def sourceLines (header : String) : Option (List String) :=
  strip header.toList .code {}

/-- Reuse spliced, comment-free lines with the current macro definitions. -/
def selectLines (p : Settings) (defines : Defines) (lines : List String) : Option Source := do
  let s ← lines.foldlM (Scan.step p) { defs := defines, names := defines.map Prod.fst }
  guard s.branches.isEmpty
  return ⟨s.defs, s.linesRev.reverse, s.names, s.includes.reverse⟩

/-- Process a header with the definitions active at its inclusion site. -/
def selectFrom (p : Settings) (defines : Defines) (header : String) : Option Source :=
  (sourceLines header).bind (selectLines p defines)

end Vive.C.Preprocessor
