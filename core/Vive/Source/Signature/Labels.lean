-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.Types
import Vive.Surface.Frame.TypeAnnotation

namespace Vive.Source

def Signature.hasElseSlot (frame : Signature) :=
  frame.entry.any fun f => match f with
    | .slot a => a.name == "else"
    | _ => false

def operandTypes (types : Std.HashMap String String) :=
  Std.HashMap.ofList (types.toList.map fun (name,ty) =>
    (SourceSlots.operandName name,Surface.Frame.mapAnchors ty SourceSlots.operandName))

/-- Entry positions, access modes and ownership on each exit are unchanged.
    Rename loan roots along with the places they borrow. -/
def Signature.relabel (frame : Signature) (name : String → String) : Signature :=
  let entry := frame.entry.map fun
    | .slot f => Field.slot {f with name := name f.name, type := f.type.map (Surface.Frame.mapAnchors · name)}
    | other => other
  let field := fun (n : String) => match n.splitOn ":" with
    | [label,ty] => name label ++ ":" ++ Surface.Frame.mapAnchors ty name
    | _ => name n
  let exit := fun (e : Exit) => {e with fields := e.fields.map field}
  let logical := frame.logical.map fun l => {l with
    consumed := .ofList (l.consumed.names.map name), success := l.success.map name, failure := l.failure.map name
    defaults? := l.defaults?.map (·.map fun (n,v) => (name n,v))
    inputPaths? := l.inputPaths?.map (·.map fun (n,path) => (name n,path))}
  {frame with entry, ok := exit frame.ok, err := exit frame.err, logical, openReceiver? := frame.openReceiver?.map name}

end Vive.Source
