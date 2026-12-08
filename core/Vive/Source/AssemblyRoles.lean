-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Assembly

/-! Fixed register names scoped to one literal instruction block. -/
namespace Vive.Source.AssemblyText

private abbrev Bindings := Std.HashMap String String

structure Roles where
  bindings : Bindings := {}
  opened : Bool := false

private def group (roles : Bindings) (names : Array String) (physical : String) : Except String Bindings := do
  let mark := if physical.startsWith "%" then "%" else ""
  let reg := physical.drop mark.length
  let values ← match Core.Assembly.registerRange? reg with
    | some (bank,first,stop) => do
      unless stop - first == names.size do throw s!"expected {stop-first} register roles for '{physical}'"
      pure ((List.range names.size).map fun i => mark ++ bank ++ toString (first + i))
    | none => do
      let [name] := names.toList | throw s!"expected one register role for '{physical}'"
      let bank :: suffix := reg.splitOn "." | throw s!"expected a register for '{name}'"
      unless Vive.Identifier.valid bank && suffix.all (fun s => !s.isEmpty && s.toSubstring.all Char.isAlphanum) do
        throw s!"invalid register spelling '{physical}'"
      pure [physical]
  let mut roles := roles
  for (name,value) in names.toList.zip values do
    if roles.contains name then throw s!"duplicate register role '{name}'"
    roles := roles.insert name value
  return roles

def namedHeader (row : Substring) := (row.trimLeft.dropPrefix? "instructions".toSubstring).any fun rest =>
  rest.front.isWhitespace && (rest.takeWhile (· != '#')).contains ':'

def prepare (row : Substring) : Except String Roles := do
  unless namedHeader row do return {}
  let tail := (row.trimLeft.drop "instructions".length).takeWhile (· != '#')
  let (opened,tokens) := match tail.trimLeft.toString.split Char.isWhitespace with
    | ".." :: rest => (true,rest)
    | rest => (false,rest)
  let mut bindings : Bindings := {}
  let mut names := #[]
  for token in tokens do
    if token.isEmpty then continue
    let name :: value := token.splitOn ":" | throw "expected a register role"
    unless Vive.Identifier.valid name do throw s!"invalid register role '{name}'"
    names := names.push name
    match value with
    | [] => pure ()
    | [reg] =>
      bindings ← group bindings names reg
      names := #[]
    | _ => throw s!"invalid binding for register role '{name}'"
  unless names.isEmpty do throw s!"expected a register for '{names.back!}'"
  return { bindings, opened }

/-- Brace suffixes after the register token are copied literally. -/
private def decorated (tail : String) : Bool :=
  let pieces := tail.trimRight.splitOn "}"
  pieces.getLast? == some "" && pieces.dropLast.all fun piece =>
    piece.startsWith "{" && piece.length > 1 && !(piece.drop 1).contains '{'

def operand (roles : Roles) (chars : List Char) : List Char := Id.run do
  let space := chars.takeWhile Char.isWhitespace
  let token := chars.drop space.length
  let marked := token.head? == some '@'
  unless marked || roles.opened do return chars
  let rest := if marked then token.drop 1 else token
  let name := rest.takeWhile (fun c => c.isAlphanum || c == '_')
  let some reg := roles.bindings[String.mk name]? | return chars
  let suffix := rest.drop name.length
  return if decorated (String.mk suffix) then space ++ reg.toList ++ suffix else chars

private def operands (roles : Roles) (depth : Nat) (quoted : Option Char) (part : List Char) : List Char → List Char
  | [] => operand roles part.reverse
  | '\\' :: c :: rest => operands roles depth quoted (c :: '\\' :: part) rest
  | c :: rest =>
    if let some quote := quoted then
      operands roles depth (if c == quote then none else quoted) (c :: part) rest
    else if c == '"' || c == '\'' then operands roles depth (some c) (c :: part) rest
    else if c == '(' || c == '[' || c == '{' then operands roles (depth+1) none (c :: part) rest
    else if c == ')' || c == ']' || c == '}' then operands roles (depth-1) none (c :: part) rest
    else if depth == 0 && c == ',' then operand roles part.reverse ++ [c] ++ operands roles 0 none [] rest
    else if depth == 0 && (c == ';' || (c == '#' && (rest.isEmpty || rest.head?.any Char.isWhitespace || part.any (!·.isWhitespace))) ||
        (c == '/' && (rest.head? == some '/' || rest.head? == some '*'))) then
      operand roles part.reverse ++ c :: rest
    else operands roles depth none (c :: part) rest

/-- Preserve labels and the mnemonic. Directive arguments are literal. -/
private def mnemonic (roles : Roles) (started directive : Bool) : List Char → List Char
  | [] => []
  | ':' :: rest => ':' :: mnemonic roles false false rest
  | c :: rest =>
    if c.isWhitespace then
      if directive then c :: rest
      else if started then c :: operands roles 0 none [] rest
      else c :: mnemonic roles false false rest
    else c :: mnemonic roles true (directive || (!started && (c == '.' || c == '/'))) rest

def rename (roles : Roles) (text : List Char) :=
  if roles.bindings.isEmpty || (!roles.opened && !text.contains '@') then text else mnemonic roles false false text

end Vive.Source.AssemblyText
