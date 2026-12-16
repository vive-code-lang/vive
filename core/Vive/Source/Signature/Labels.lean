-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.Types
import Vive.Surface.Frame.TypeAnnotation

namespace Vive.Source

/-- Qualified inputs reserve their public root even if each leaf uses a private slot. -/
def Signature.inputRoots (frame : Signature) :=
  ((frame.logical.bind (·.inputPaths?)).getD []).filterMap (·.2.head?)

def Signature.protectedSlots (frame : Signature) :=
  frame.entry.filterMap fun f => match f with
    | .slot a => (SourceSlots.protectedNames.lookup a.name).map fun n => (a.name,n)
    | _ => none

def operandTypes (types : Std.HashMap String String) : Std.HashMap String String :=
  types.fold (init := {}) fun out name ty =>
    out.insert (SourceSlots.operandName name) (Surface.Frame.mapAnchors ty SourceSlots.operandName)

def relabelField (name : String → String) (n : String) :=
  if !n.contains ':' then name n else match slotField? n with
  | some (label,some ty) => name label ++ ":" ++ Surface.Frame.mapAnchors ty name
  | _ => name n

/-- Entry positions, access modes and ownership on each exit are unchanged.
    Rename loan roots along with the places they borrow. -/
def Signature.relabel (frame : Signature) (name : String → String) : Signature :=
  let entry := frame.entry.map fun
    | .slot f => Field.slot {f with name := name f.name, type := f.type.map (Surface.Frame.mapAnchors · name)}
    | other => other
  let exit := fun (e : Exit) => {e with fields := e.fields.map (relabelField name)}
  let logical := frame.logical.map fun l => {l with
    consumed := .ofList (l.consumed.names.map name), success := l.success.map name, failure := l.failure.map name
    defaults? := l.defaults?.map (·.map fun (n,v) => (name n,v))
    inputPaths? := l.inputPaths?.map (·.map fun (n,path) => (name n,path))}
  {frame with entry, ok := exit frame.ok, err := exit frame.err, logical, openReceiver? := frame.openReceiver?.map name}

end Vive.Source
