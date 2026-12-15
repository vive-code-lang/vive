-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Physical
import Vive.Core.Native.ObjectC.Machine.Scope
import Vive.C.Mapped.Worker.Typedefs
import Vive.Certification
import Vive.Certification.Traversal

namespace Vive.Core.Native.ObjectC.Machine
open C.Objects.Machine (Code Block)
open Reference (VacantLocals)

/-- A Core view is carried by a const or mutable byte descriptor
    independently of its logical stride. -/
def declaration (ty : Ty) (name : String) := match ty.byteCarrier with
  | .bytes | .view false _ => name == "vv_bytes"
  | .mutbytes | .view true _ => name == "vv_mutbytes"
  | .slice _ => name == "vv_slice"
  | .array .. | .named .. | .ref .. => (C.Objects.Storage.named name).isNone
  | t => (stage (.scalar t)).any fun k => decide (C.Objects.Storage.named name = some (representedAs k name))

def writable (vars : C.Objects.Machine.Vars) : C.Scalar.Place → Bool
  | .field p _ => writable vars p
  | p => ((C.Objects.Machine.index vars p).bind (vars[·]?)).any fun v => !v.constant

def writes (vs : C.Objects.Machine.Vars) : Block → Bool
  | .ret .. | .jump .. | .branch .. => true
  | .assign p .. | .equal p .. | .byte _ {action := .load p, ..} |
    .object (.reborrow p ..) | .object (.fill p ..) | .object (.window p ..) | .object (.project p ..) | .object (.read p ..) => writable vs p
  | .object (.write _ g ..) => C.Objects.Machine.kind vs g.view == some "vv_mutbytes"
  | .packed t => match t.action with
    | .load p => writable vs p
    | .store _ => C.Objects.Machine.kind vs t.view == some "vv_mutbytes"
  | .fragment f => f.body.all fun action => match action with
    | .assign (.outer p) _ | .overflow _ _ _ (.outer p) _ => writable vs p
    | _ => true
  | .byte _ t => C.Objects.Machine.kind vs t.view == some "vv_mutbytes"

def declarations (q : CheckedProc) (c : Code) :=
  let vars := c.worker.vars
  decide ((vars.map (·.name)).Nodup) &&
    (q.decl.slots.drop vars.length).all (fun s => s.placeHome.isSome || s.ty == .word) &&
    (q.decl.slots.zip vars).all (fun (s,v) => declaration s.ty v.ty) &&
    c.blocks.all (fun (_,b) => b.all (writes vars))

def layout (q : CheckedProc) (c : Code) :=
  c.worker.entry = C.label 0 ∧ q.decl.args.length = c.worker.params.length ∧
    VacantLocals q q.decl.locals.length ∧ q.decl.nativeLeaf.isNone ∧ declarations q c ∧ c.worker.locals.length ≤ q.decl.locals.length

instance : Decidable (layout q c) := by unfold layout; infer_instance

open C.Mapped.Body (Products)

def RealType (w : Code) (name : String) (k : Kind) (defs : Products := {}) : Prop := match k with
  | .number k => C.Objects.Storage.named name = some (representedAs k name)
  | .view _ => name = "vv_bytes" ∨ name = "vv_mutbytes"
  | .slice _ | .external .. | .section .. | .incoming _ false => name = "vv_slice"
  | .object s => ABI.Physical w.registry name s
  | .reference s | .element s _ | .incoming s true => ∃ ty, w.references.lookup name = some ty ∧ ABI.Physical w.registry ty s
  | .words n => defs.entries.lookup name = some (.fields (List.replicate n "uint64_t"))
  | .other => False

def readType (w : Code) (name : String) (defs : Thunk Products) : (k : Kind) → Option (PLift (RealType w name k defs.get))
  | .number k => if h : C.Objects.Storage.named name = some (representedAs k name) then some ⟨h⟩ else none
  | .view _ => if h : name = "vv_bytes" ∨ name = "vv_mutbytes" then some ⟨h⟩ else none
  | .slice _ | .external .. | .section .. | .incoming _ false => if h : name = "vv_slice" then some ⟨h⟩ else none
  | .object s => ABI.physical w.registry name s
  | .reference s | .element s _ | .incoming s true => match h : w.references.lookup name with
    | none => none
    | some ty => do
      let actual ← ABI.physical w.registry ty s
      return ⟨⟨ty,h,actual.down⟩⟩
  | .words n => if h : defs.get.entries.lookup name = some (.fields (List.replicate n "uint64_t")) then some ⟨h⟩ else none
  | .other => none

/-- At every local, the native type represents its logical shape.
    This includes the pointee type of local reference typedefs. -/
def Declared (rs : List Record) (q : CheckedProc) (w : Code) (defs : Products := {}) :=
  ∀ row ∈ q.decl.slots.zip w.worker.vars, RealType w row.2.ty (kind rs row.1.ty) defs

def types (rs : List Record) (q : CheckedProc) (w : Code) (defs : Thunk Products := Thunk.pure {}) :
    Certification.Result (PLift (Declared rs q w defs.get)) :=
  Certification.all (fun row : Slot × C.Objects.Variable =>
    match readType w row.2.ty defs (kind rs row.1.ty) with
    | some ok => .ok ok
    | none => .error ⟨q.decl.name,none,s!"different C storage at {row.2.name}"⟩) (q.decl.slots.zip w.worker.vars)

end Vive.Core.Native.ObjectC.Machine
