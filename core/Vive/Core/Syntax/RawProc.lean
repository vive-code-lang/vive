import Vive.Source.Signature
import Vive.Core.LayoutFamilies
import Vive.Core.LiteralTable
import Vive.Source.Ambient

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
  nativeLeaf : Option NativeLeaf := none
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
    { header, name, sig, isPrivate := true, nativeLeaf := some (.external symbol), foreignMode := mode }

def RawProc.ambient (header : Line) (name spelling : String) (expr : List String) : Result RawProc := do
  let op ← Source.Ambient.operation spelling expr
  return { header, name := ← identifier name, sig := ← Source.Ambient.signature op,
           isPrivate := true, nativeLeaf := some (.ambient op) }

/-- Instructions following a pipe keep assembler punctuation and comments. -/
def RawProc.assembly (header : Line) (args : List String) (body : Array Line) : Result RawProc := do
  let "proc" :: name :: sig := args | throw "expected private asm proc NAME in ..."
  let mut variants : List Assembly.Variant := []
  for line in body do
    match line.words, variants with
    | "target" :: arch :: features, previous =>
      let arch ← match arch with
        | "aarch64" => pure Assembly.Arch.aarch64
        | "x86_64" => pure Assembly.Arch.x86_64
        | name => if name.startsWith "__" && Vive.Identifier.valid name then pure (.targetMacro name)
                  else throw s!"{line.location}: expected an architecture or target macro"
      let features ← features.mapM fun f => do
        let some feature := Assembly.Feature.parse arch f | throw s!"{line.location}: invalid ISA feature '{f}'"
        return feature
      variants := {arch, features} :: previous
    | "clobber" :: regs, v :: tail =>
      unless regs.all (fun r => Vive.Identifier.valid
        (if r.startsWith "$" then (r.toSubstring.drop 1).toString else r)) do
        throw s!"{line.location}: invalid register clobber"
      variants := {v with clobbers := v.clobbers ++ regs} :: tail
    | ["|", instruction], v :: tail =>
      variants := {v with instructions := v.instructions.push instruction} :: tail
    | _, _ => throw s!"{line.location}: expected target, register clobber or | instruction"
  if variants.isEmpty || variants.any (·.instructions.isEmpty) then throw "empty assembly implementation"
  return {header, name := ← identifier name, sig, isPrivate := true, foreignMode := .noescape,
          nativeLeaf := some (.assembly variants.reverse)}

end Vive.Core.Syntax
