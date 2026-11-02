import Vive.Source.Signature
import Vive.Core.LayoutFamilies
import Vive.Core.LiteralTable

/-! Raw procedure declarations collected before linked names and layouts are resolved. -/
namespace Vive.Core.Syntax

open Vive.SourceSlots (identifier)

def expectedDeclaration : String :=
  "expected an import, type, record, resource, procedure, method, binding, table or map declaration"

structure RawProc where
  header : Line
  name : String
  sig : List String
  frame : Option Vive.Source.Signature := none
  cold : Bool := false
  isPrivate : Bool
  body : Array Line := #[]
  byteMap : Option MapSpec := none
  mapArgs : Option (List String) := none
  tableWidth : Option WordWidth := none
  foreignSymbol : Option String := none
  foreignMode : ForeignMode := .localCall
  isMethod : Bool := false
  deriving Inhabited

def RawProc.expandMap (sets : List LayoutSet) (ln : Line) (isPrivate : Bool) (args : List String) : Result (List RawProc) := do
  let message := "expected 'map name [reverse] input-layout output-layout procedure' or 'map name inplace layout procedure'"
  let name :: layouts := args | throw message
  let reverseInput := layouts.head? == some "reverse"
  let src :: dst :: mapper :: opts := (if reverseInput then layouts.drop 1 else layouts) | throw message
  let capture ← match opts with
    | [] => pure none
    | ["with", "word"] => pure (some MapCapture.word)
    | ["with", "bytes"] => pure (some MapCapture.bytes)
    | _ => throw "expected map option 'with word' or 'with bytes'"
  let mapper ← identifier mapper
  return (← layoutInstances sets name src dst).map fun (name, input, separateOutput) =>
    let spec := { input, separateOutput, mapper, capture, reverseInput : MapSpec }
    { header := ln, name, sig := [], isPrivate, byteMap := some spec }

def RawProc.pendingMap (ln : Line) (isPrivate : Bool) (args : List String) : RawProc :=
  { header := ln, name := "", sig := [], isPrivate, mapArgs := some args }

def RawProc.table (ln : Line) (isPrivate : Bool) (args : List String) : Result RawProc := do
  let [name, width] := args | throw "expected 'table name u8|u16|u32|u64'"
  return { header := ln, name := ← identifier name, sig := [], isPrivate, tableWidth := some (← Core.tableWidth width) }

def RawProc.foreign (header : Line) (args : List String) : Result RawProc :=
  match args with
  | "trusted" :: contract :: "nounwind" :: "proc" :: name :: "c" :: symbol :: sig => do
    let mode ← match contract with
      | "threadsafe" => pure ForeignMode.threadSafe
      | "transfer" => pure ForeignMode.transport
      | _ => throw "expected threadsafe or transfer foreign contract"
    return make name symbol sig mode
  | "trusted" :: "nounwind" :: "noescape" :: "proc" :: name :: "c" :: symbol :: sig =>
    pure (make name symbol sig .noescape)
  | "trusted" :: "nounwind" :: "proc" :: name :: "c" :: symbol :: sig =>
    pure (make name symbol sig .localCall)
  | _ => throw expectedDeclaration
where
  make (name symbol : String) (sig : List String) (mode : ForeignMode) : RawProc :=
    { header, name, sig, isPrivate := true, foreignSymbol := some symbol, foreignMode := mode }

end Vive.Core.Syntax
