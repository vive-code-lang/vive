import Vive.Core.Syntax.Map
import Vive.Core.LiteralTable
import Vive.Source.Ambient
import Vive.Core.Syntax.Assembly

/-! Raw procedure declarations collected before linked names and layouts are resolved. -/
namespace Vive.Core.Syntax

open Vive.SourceSlots (declaration)

def expectedDeclaration : List String → String
  | ["end"] => "unexpected 'end'. Remove this line. A dedent closes an indented declaration."
  | "private" :: "host" :: _ =>
    "A borrowed host schema must be public. Write 'pub host' in a module or 'host' in an indented file."
  | _ => "expected an import, type, record, resource, procedure, method, binding, table or map declaration"

structure RawProc where
  peer? : Option String := none
  header : Line
  name : String
  sourceName? : Option String := none
  sourceSlots : List (String × String) := []
  sig : List String
  frame : Option Vive.Source.Signature := none
  cold : Bool := false
  isPrivate : Bool
  body : Array Line := #[]
  byteMap : Option MapSpec := none
  tableWidth : Option WordWidth := none
  nativeLeaf : Option NativeLeaf := none
  foreignMode : ForeignMode := .localCall
  callback : Option (String × List String) := none
  effect : Option (Bool × String) := none
  isMethod : Bool := false
  abi : Option String := none
  deriving Inhabited

def RawProc.mapping (header : Line) (isPrivate : Bool) (sourceName? : Option String) (args : List String) : Result RawProc := do
  let h ← MapHeader.parse args
  return {header, name := h.name, sourceName?, sig := [], isPrivate, byteMap := some (← h.spec isPrivate)}

/-- Only a column produced by a schema has a qualified worker name. -/
def RawProc.tableName (column : Bool) (name : String) : Result String :=
  if column && SourceSlots.columnName name then .ok name
  else declaration name

def RawProc.table (ln : Line) (isPrivate : Bool) (args : List String) (column := false) : Result RawProc := do
  let [name, width] := args | throw "expected 'table name u8|u16|u32|u64'"
  return { header := ln, name := ← RawProc.tableName column name, sig := [], isPrivate, tableWidth := some (← Core.tableWidth width) }

def RawProc.ambient (header : Line) (name spelling : String) (expr : List String) : Result RawProc := do
  let op ← Source.Ambient.operation spelling expr
  return { header, name := ← declaration name, sig := ← Source.Ambient.signature op,
           isPrivate := true, nativeLeaf := some (.ambient op) }

/-- Instructions following a pipe keep assembler punctuation and comments. -/
def RawProc.assembly (header : Line) (args : List String) (body : Array Line) : Result RawProc := do
  let "proc" :: name :: sig := args | throw "expected asm proc NAME in ..."
  let variants ← body.foldlM Assembly.add []
  if variants.isEmpty then throw "empty assembly implementation"
  return {header, name := ← declaration name, sig, isPrivate := true, foreignMode := .noescape,
          nativeLeaf := some (.assembly variants.reverse)}

end Vive.Core.Syntax

