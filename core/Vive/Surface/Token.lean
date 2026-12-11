-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier
import Std

/-! Located spellings shared by readers, diagnostics and checked declarations. -/
namespace Vive.Surface

structure Site where
  line : Nat
  column : Nat
  /-- Distinguishes generated siblings that share the same authored location. -/
  ordinal : Nat := 0
  deriving Inhabited, Repr

def Site.atPosition (line column : Nat) : Site := {line,column}

/-- Name resolution retains an original spelling. Static expansion may
    instead need the private binding of an authored literal selector. -/
inductive TokenRole where
  | ordinary
  | spelling (name : String)
  | member (key : String)
  deriving Inhabited, Repr, DecidableEq

structure Token extends Site where
  text : String
  role : TokenRole := .ordinary
  /-- Width of the authored spelling before substitution. -/
  width : Nat := text.length
  deriving Inhabited, Repr

def Site.token (s : Site) (text : String) : Token := {s with text}

/-- Exclusive end of the authored spelling, in Unicode scalars. -/
def Token.endColumn (t : Token) := t.column + t.width

/-- One rewritten word spans its first and last authored spellings. -/
def Token.widthThrough (t last : Token) := last.endColumn - t.column

/-- Original bare spelling after call qualification or place projection. -/
@[inline] def Token.constructorName (t : Token) : Option String :=
  match t.role with
  | .spelling name => some name
  | _ => none

def Token.tagName (t : Token) := t.constructorName.getD t.text

def Token.isBase10 (t : Token) :=
  t.text.front.isDigit && !t.text.startsWith "0x"

def Token.isDecimal (t : Token) :=
  t.isBase10 && (t.text.contains '.' || t.text.contains 'e' || t.text.contains 'E')

def failAt (path : String) (site : Site) (code message : String) : Except String α :=
  .error s!"{path}:{site.line}:{site.column}: {code}: {message}"

private def keywords : Std.HashSet String := .ofList ["module","import","pub","domain","resource","type","record","interface",
      "impl","const","view","edit","take","using","return","if","else","while","for","parallel","in","match",
      "scope","break","continue","unsafe","spawn","await","true","false"]

def reserved (name : String) := keywords.contains name

def validName (name : String) : Bool := Identifier.valid name && !reserved name

/-- A following type name distinguishes a sum declaration from a function named sum. -/
def startsSum (head next : String) : Bool := head == "sum" && validName next

/-- A call's located token covers its complete, possibly qualified callee name. -/
def callName (root : Token) (fields : Array Token) : Token :=
  if fields.isEmpty then root else {root with text := String.intercalate "." (root.text :: fields.toList.map (·.text))}

/-- Recover the spelling represented by a source coordinate in an editor diagnostic.
    Field reads have separate tokens; a qualified function call carries one name. -/
def tokenAtColumn (tokens : Array Token) (column : Nat) : Option Token := do
  let i ← tokens.findIdx? (·.column == column)
  let root := tokens[i]!
  let mut j := i+1
  let mut fields := #[]
  while (tokens[j]?).any (·.text == ".") do
    let some field := tokens[j+1]? | break
    unless validName field.text do break
    fields := fields.push field
    j := j+2
  return if (tokens[j]?).any (·.text == "(") then callName root fields else root

end Vive.Surface
