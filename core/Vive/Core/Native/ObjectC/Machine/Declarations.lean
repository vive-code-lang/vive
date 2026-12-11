-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Physical
import Vive.Core.Native.ObjectC.Machine.Scope
import Vive.Certification
import Vive.Certification.Traversal

namespace Vive.Core.Native.ObjectC.Machine
open C.Objects.Machine (Code)

def RealType (w : Code) (name : String) : Kind → Prop
  | .number k => C.Objects.Storage.named name = some (representedAs k name)
  | .view _ => name = "vv_bytes" ∨ name = "vv_mutbytes"
  | .slice _ | .external .. | .section .. | .incoming _ false => name = "vv_slice"
  | .object s => ABI.Physical w.registry name s
  | .reference s | .element s | .incoming s true => ∃ ty, w.references.lookup name = some ty ∧ ABI.Physical w.registry ty s
  | .other => False

def readType (w : Code) (name : String) : (k : Kind) → Option (PLift (RealType w name k))
  | .number k => if h : C.Objects.Storage.named name = some (representedAs k name) then some ⟨h⟩ else none
  | .view _ => if h : name = "vv_bytes" ∨ name = "vv_mutbytes" then some ⟨h⟩ else none
  | .slice _ | .external .. | .section .. | .incoming _ false => if h : name = "vv_slice" then some ⟨h⟩ else none
  | .object s => ABI.physical w.registry name s
  | .reference s | .element s | .incoming s true => match h : w.references.lookup name with
    | none => none
    | some ty => do
      let actual ← ABI.physical w.registry ty s
      return ⟨⟨ty,h,actual.down⟩⟩
  | .other => none

/-- At every local, the native type represents its logical shape.
    This includes the pointee type of local reference typedefs. -/
def Declared (rs : List Record) (q : CheckedProc) (w : Code) :=
  ∀ row ∈ q.decl.slots.zip w.worker.vars, RealType w row.2.ty (kind rs row.1.ty)

def types (rs : List Record) (q : CheckedProc) (w : Code) : Certification.Result (PLift (Declared rs q w)) :=
  Certification.all (fun row : Slot × C.Objects.Variable =>
    match readType w row.2.ty (kind rs row.1.ty) with
    | some ok => .ok ok
    | none => .error ⟨q.decl.name,none,s!"different C storage at {row.2.name}"⟩) (q.decl.slots.zip w.worker.vars)

end Vive.Core.Native.ObjectC.Machine
