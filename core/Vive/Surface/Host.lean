-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Worklist
import Vive.Surface.Provider.Model
import Vive.Surface.Host.Path
import Vive.Surface.Host.Types

namespace Vive.Surface.Host

def sourceType (t : Core.Ty) : Except String Ty :=
  match sourceType? t with
  | some ty => .ok ty
  | none => .error s!"unsupported Core host field '{t.spelling}'"

/-- A host view exposes the entire record without transfer or loan authority. -/
def available (n : Provider.Nominal) : Bool :=
  n.constructible && !n.resource && !n.hostOwned && n.params.isEmpty &&
    n.anchor.isNone && n.anchorView?.isNone && n.anchorField?.isNone &&
    n.pairedRoots?.isNone && n.pairedFields?.isNone && n.alternatives.isEmpty

def field (root : String) (f : Core.Declarations.ReadableField) : Except String (String × Ty) := do
  let ty ← (sourceType f.ty).mapError fun why => s!"{root}.{f.name}: {why}"
  return (f.name,ty)

def readFields (catalog : Provider.Catalog) (root : String) : Except String (Array (String × Ty)) := do
  let some decl := catalog.nominals[root]? | throw s!"missing checked public host schema: {root}"
  let n ← decl.read root
  unless n.hostView do throw s!"{root}: requires the exact checked hostView marker"
  unless available n do throw s!"{root}: requires a complete available public host schema"
  return (← n.fields.mapM (field root)).toArray

def child? : Ty → Option String
  | .host name | .hostSlice (.host name) => some name
  | _ => none

def enqueue (fields : Array (String × Ty)) (pending : List String) :=
  fields.foldl (fun todo f => (child? f.2).elim todo (· :: todo)) pending

def visit (catalog : Provider.Catalog) : Analysis.Worklist.Visitor String Schemas :=
  fun root pending known => do
    if known.contains root then return (pending,known)
    let fields ← readFields catalog root
    return (enqueue fields pending,known.insert root fields)

/-- Add one public root and its reachable records. Sharing the result across roots
    visits each record once and keeps errors with the original request. -/
def collect (catalog : Provider.Catalog) (known : Schemas) (name : String) : Except String Schemas :=
  Analysis.Worklist.run [name] known (visit catalog)

def schemas (catalog : Provider.Catalog) (roots : Array String) : Except String Schemas :=
  Analysis.Worklist.run roots.toList {} (visit catalog)

end Vive.Surface.Host
