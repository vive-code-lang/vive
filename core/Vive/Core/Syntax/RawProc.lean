import Vive.Source.Signature.Modes
import Vive.Core.LayoutFamilies
import Vive.Core.LiteralTable
import Vive.Source.Ambient
import Vive.Core.Syntax.Assembly

/-! Raw procedure declarations collected before linked names and layouts are resolved. -/
namespace Vive.Core.Syntax

open Vive.SourceSlots (identifier)

def expectedDeclaration : List String → String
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
  mapArgs : Option (List String) := none
  tableWidth : Option WordWidth := none
  nativeLeaf : Option NativeLeaf := none
  foreignMode : ForeignMode := .localCall
  callback : Option (String × List String) := none
  effect : Option (Bool × String) := none
  isMethod : Bool := false
  abi : Option String := none
  deriving Inhabited

/-- The source and destination still contain lexical layout operands here.
    Domain resolution happens after gathering the module's layout sets. -/
structure MapHeader where
  name : String
  src : String
  dst : String
  mapper : String
  capture : Option MapCapture
  reverseInput : Bool
  spawn? : Option Bool

def MapHeader.readCapture : List String → Result (Option MapCapture)
  | [] => pure none
  | ["with", "word"] => pure (some .word)
  | ["with", "bytes"] => pure (some .bytes)
  | _ => throw "expected map option 'with word' or 'with bytes'"

def MapHeader.parse (args : List String) : Result MapHeader := do
  let message := "expected 'map name [reverse] input-layout output-layout procedure' or 'map name inplace layout procedure'"
  let name :: layouts := args | throw message
  let reverseInput := layouts.head? == some "reverse"
  let src :: dst :: mapper :: opts := (if reverseInput then layouts.drop 1 else layouts) | throw message
  let (spawn?,opts) := Source.splitSpawn opts
  let capture ← readCapture opts
  let mapper ← identifier mapper
  return {name, src, dst, mapper, capture, reverseInput, spawn?}

def MapHeader.worker (h : MapHeader) (ln : Line) (isPrivate : Bool)
    (variant : String × ByteLayout × Option ByteLayout) : RawProc :=
  let (name, input, separateOutput) := variant
  let spec : MapSpec := {
    input, separateOutput, mapper := h.mapper, capture := h.capture
    reverseInput := h.reverseInput, spawn? := Source.spawnPermission isPrivate h.spawn?}
  { header := ln, name, sig := [], isPrivate, byteMap := some spec }

def RawProc.expandMap (sets : List LayoutSet) (ln : Line) (isPrivate : Bool) (args : List String) : Result (List RawProc) := do
  let h ← MapHeader.parse args
  return (← layoutInstances sets h.name h.src h.dst).map (h.worker ln isPrivate)

def RawProc.pendingMap (ln : Line) (isPrivate : Bool) (args : List String) : RawProc :=
  { header := ln, name := "", sig := [], isPrivate, mapArgs := some args }

def RawProc.table (ln : Line) (isPrivate : Bool) (args : List String) : Result RawProc := do
  let [name, width] := args | throw "expected 'table name u8|u16|u32|u64'"
  return { header := ln, name := ← identifier name, sig := [], isPrivate, tableWidth := some (← Core.tableWidth width) }

def RawProc.ambient (header : Line) (name spelling : String) (expr : List String) : Result RawProc := do
  let op ← Source.Ambient.operation spelling expr
  return { header, name := ← identifier name, sig := ← Source.Ambient.signature op,
           isPrivate := true, nativeLeaf := some (.ambient op) }

/-- Instructions following a pipe keep assembler punctuation and comments. -/
def RawProc.assembly (header : Line) (args : List String) (body : Array Line) : Result RawProc := do
  let "proc" :: name :: sig := args | throw "expected asm proc NAME in ..."
  let variants ← body.foldlM Assembly.add []
  if variants.isEmpty then throw "empty assembly implementation"
  return {header, name := ← identifier name, sig, isPrivate := true, foreignMode := .noescape,
          nativeLeaf := some (.assembly variants.reverse)}

end Vive.Core.Syntax

