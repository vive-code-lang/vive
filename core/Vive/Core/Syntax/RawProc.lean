import Vive.Core.Syntax.Map
import Vive.Core.LiteralTable
import Vive.Source.Ambient
import Vive.Source.Procedure
import Vive.Core.Syntax.Assembly

/-! Raw procedure declarations collected before linked names and layouts are resolved. -/
namespace Vive.Core.Syntax

open Vive.SourceSlots (declaration)

def expectedDeclaration : List String → String
  | ["end"] => "unexpected 'end'. Remove this line. A dedent closes an indented declaration."
  | "private" :: "host" :: _ =>
    "A borrowed host schema must be public. Write 'pub host' in a module or 'host' in an indented file."
  | _ => "expected an import, type, record, resource, procedure, method, binding, table or map declaration"

inductive Worker where
  | code (p : Source.Procedure)
  | method (frame : Source.Signature)
  | foreign (binding : Source.ForeignBinding)
  | map (spec : MapSpec)
  | table (width : WordWidth)
  deriving Inhabited

structure RawProc where
  peer? : Option String := none
  header : Line
  name : String
  sourceName? : Option String := none
  sourceSlots : List (String × String) := []
  isPrivate : Bool
  body : Array Line := #[]
  worker : Worker
  deriving Inhabited

def RawProc.mapping (header : Line) (isPrivate : Bool) (sourceName? : Option String) (args : List String) : Result RawProc := do
  let h ← MapHeader.parse args
  return {header, name := h.name, sourceName?, isPrivate, worker := .map (← h.spec isPrivate)}

/-- Only a column produced by a schema has a qualified worker name. -/
def RawProc.tableName (column : Bool) (name : String) : Result String :=
  if column && SourceSlots.columnName name then .ok name
  else declaration name

def RawProc.table (ln : Line) (isPrivate : Bool) (args : List String) (column := false) : Result RawProc := do
  let [name, width] := args | throw "expected 'table name u8|u16|u32|u64'"
  return { header := ln, name := ← RawProc.tableName column name, isPrivate, worker := .table (← Core.tableWidth width) }

def RawProc.signature (given : Option Source.Procedure) (words : List String) : Result Source.Signature :=
  match given with
  | some p => .ok p.frame
  | none => Source.Signature.parse words

def RawProc.native (header : Line) (name : String) (frame : Source.Signature)
    (target : NativeLeaf) (mode : ForeignMode) : RawProc :=
  {header,name,isPrivate := true,worker := .foreign ⟨⟨name,frame,false⟩,target,mode,none,none,none⟩}

def RawProc.ambient (header : Line) (name spelling : String) (expr : List String) : Result RawProc := do
  let op ← Source.Ambient.operation spelling expr
  return native header (← declaration name) (← Source.Ambient.signature op) (.ambient op) .localCall

/-- Instructions following a pipe keep assembler punctuation and comments. -/
def RawProc.assembly (header : Line) (args : List String) (body : Array Line)
    (given : Option Source.Procedure := none) : Result RawProc := do
  let "proc" :: name :: slots := args | throw "expected asm proc NAME in ..."
  let variants ← body.foldlM Assembly.add []
  if variants.isEmpty then throw "empty assembly implementation"
  return native header (← declaration name) (← signature given slots) (.assembly variants.reverse) .noescape

end Vive.Core.Syntax

