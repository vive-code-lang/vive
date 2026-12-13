-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Procedure
import Vive.Surface.Frame.TypeAnnotation

namespace Vive.Source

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
    consumed := l.consumed.map name, success := l.success.map name, failure := l.failure.map name
    defaults? := l.defaults?.map (·.map fun (n,v) => (name n,v))
    inputPaths? := l.inputPaths?.map (·.map fun (n,path) => (name n,path))}
  {frame with entry, ok := exit frame.ok, err := exit frame.err, logical, openReceiver? := frame.openReceiver?.map name}

/-- The implementation was checked with its local place names. Publish
    the declaration's labels on the resolved frame in the client header. -/
def Declaration.publicLabels (d : Declaration) : Declaration := Id.run do
  if d.sourceSlots.isEmpty then return d
  let some proc := d.procedure | return d
  let names := Std.HashMap.ofList d.sourceSlots
  return d.writeFrame (proc.frame.relabel fun n => names.getD n n)

end Vive.Source
