-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax
import Vive.Surface.Frame.ColumnTypes
import Vive.Surface.Frame.Operands.Words
import Vive.Surface.Frame.TypeNames
import Vive.Surface.Syntax.Lists
import Lean.Data.Json.Parser

/-! Physical directives and their braced rows. -/
namespace Vive.Surface.Frame.Data

def stringValue (t : Token) (raw : String) : Parse String := do
  match (Lean.Json.parse raw).bind Lean.Json.getStr? with
  | .ok s => return s
  | .error _ => Surface.syntaxError t "expected a quoted string"

def declarationLine (file : Option String) (at_ : Token) (words : List String) : Source.Line :=
  ⟨at_.line,words,file,at_.column⟩

def textWord (t : Token) (raw : String) : Parse String :=
  if raw.startsWith "\"" then stringValue t raw else pure raw

def fileImport (file : Option String) : Parse Source.Declaration := do
  let head ← Surface.take
  let t ← Surface.peek
  let dep ← textWord t (← parseWord ["as",";"])
  let alias ← if ← Surface.accept "as" then pure ["as",← parseWord [";"]] else pure []
  Surface.expect ";"
  return {header := declarationLine file head (["import",dep] ++ alias)}

def operands (head : Token) (op : String) : Parse (List String) := do
  let args ← parseArguments
  match op,args with
  | "import",[dep] => return [← textWord head dep]
  | _,_ => return args

def rowWords (t : Token) (op tag : String) (args : List String) : Parse (List String) := do
  match op,tag,args with
  | "table","row",xs => pure xs
  | "asm","assembly",[line] => pure ["|",← stringValue t line]
  | _,_,_ => pure (tag :: args)

def rowHead (grouped : Bool) : Parse (String × List String) := do
  if !grouped then return (← parseWord ["("], [])
  discard Surface.take
  let names ← Surface.Parser.manyWhile (fun t => Identifier.valid t.text) Surface.take
  Surface.expect ")"
  return ("(", names.toList.map Token.text ++ [")"])

def row (file : Option String) (op : String) : Parse Source.Line := do
  let t ← Surface.peek
  let key ← rowHead (op == "codes" && t.text == "(")
  let args ← parseArguments
  Surface.expect ";"
  return declarationLine file t (← rowWords t op key.1 (key.2 ++ args))

def body (file : Option String) (op : String) : Parse (Array Source.Line) := do
  if ← Surface.accept ";" then return #[]
  Surface.expect "{"
  let lines ← Surface.Parser.manyWhile (·.text != "}") (row file op)
  Surface.expect "}"
  return lines

def dataDeclaration (file : Option String) (modifier : List String) : Parse Source.Declaration := do
  let head ← Surface.peek
  if head.text == "import" && (← Surface.peekAt 1).text != "(" then return ← fileImport file
  let op ← parseWord ["("]
  let args ← operands head op
  let header := declarationLine file head (TypeNames.dataNotation (modifier ++ op :: args))
  let rows ← body file op
  return {header, body := if op == "codes" || op == "table" then ColumnTypes.annotate {} rows else rows}

end Vive.Surface.Frame.Data

