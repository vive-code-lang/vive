-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Bindings
import Vive.C.Objects.Tables
import Vive.C.TranslationUnit

namespace Vive.C.Objects
open Declarations (Registry)
open Scalar (Place)

/-- The scalar representation is specified by the C type token.
    Refinement checks are read separately from statement syntax. -/
def Storage.atom (s : Storage) : Atom :=
  ⟨match s with | .flag => .boolean | .integer rep => .integer (.structural (.full rep)),s.width,[]⟩

private def reconstruct (reg : Registry) : Nat → String → Option Layout
  | 0,_ => none
  | k+1,name => do
    if let some s := Storage.named name then return ⟨name,s.width,s.width,.scalar s.atom,.indexed⟩
    let d ← Declarations.lookup reg name
    let (body,labels) ← match d.form with
      | .array ty n => do
        let elem ← reconstruct reg k ty
        some (Body.loop n elem.size elem.body,Labels.repeated elem.labels)
      | .record _ fs => do
        guard (fs.length == d.geometry.offsets.length)
        let fields ← fs.mapM fun f => reconstruct reg k f.type_
        let names ← fs.mapM fun f => Label.read? f.name
        let labels := Labels.aggregate names.toArray (fields.toArray.map Layout.labels)
        some (Body.fields (fields.zipWith (fun f off => (f.body,off)) d.geometry.offsets),labels)
    return ⟨name,d.geometry.size,d.geometry.alignment,body,labels⟩

/-- Every acyclic typedef dependency fits within the number of
    available declarations plus its final scalar type. -/
def layout (reg : Registry) (name : String) := reconstruct reg (reg.length+1) name

def Path.place? : Path → Option Place
  | .variable id => some (.name id)
  | .point p => p.place?.map .deref
  | .member p id => p.place?.map (.field · id)
  | .first _ | .index .. => none

private def source (reg : Registry) (w : Worker) (ty : String) (path : Path) : Option Place := do
  if let some p := path.place? then
    if (binding reg w p).any (·.ty == ty) then return p
  match path with
  | .member p _ | .first p | .index p _ => source reg w ty p
  | _ => none

private def earliest : Repeat α → Option α
  | .once x => some x
  | .loop _ _ steps => steps.attach.findSome? (fun x => earliest x.val)
termination_by r => sizeOf r
decreasing_by
  have := List.sizeOf_lt_of_mem x.property
  simp; omega

/-- Infer the element and the value-side operand from the typed C
    syntax itself. An aggregate source is the lvalue enclosing the
    first copied member with the type named by the byte stride. -/
def infer (reg : Registry) (w : Worker) : Fragment → Option Context
  | .reborrow dst src .. => do
    let target := (← binding reg w dst).ty
    let source := (← binding reg w src).ty
    guard ((target == source && ["vv_bytes","vv_mutbytes","vv_slice","vv_span"].contains target) ||
      (target == "vv_bytes" && source == "vv_mutbytes"))
    return .reborrow (target != source)
  | .whole .. => none
  | .fill .. => some .fill
  | .window dst _ _ _ ty .. => do return .window (← layout reg ty) (← binding reg w dst.dst).ty
  | .project dst _ _ addr .. => do return .project (← layout reg addr.unit) (← binding reg w dst.dst).ty
  | .read dst .. | .readLocal dst .. => do return .read (← layout reg (← binding reg w dst).ty)
  | .write _ (some (ty,src)) .. => do return .write (← layout reg ty) src
  | .write _ none moves _ => do
    let m ← moves.findSome? earliest
    let ty := m.location.unit
    return .write (← layout reg ty) (← source reg w ty m.member)

private def residentContext (table : Declarations.Table) (w : Worker) (dst src : Place)
    (range : StorageRange) : Option Context := do
  let var := resolvePlace table.form? w
  guard ((← var dst).ty == "vv_slice")
  let (indirect,name) ← match var src with
    | some v => some (false,v.ty)
    | none => do
      let .deref ref := src | none
      some (true,← table.refs.get.lookup (← var ref).ty)
  match name,range with
  | "vv_buffer",.initialized | "vv_compact",.unread _ => return .whole indirect range
  | _,.fixed _ => return .whole indirect (.fixed (← table.array name).count)
  | _,_ => none

def operation (table : Declarations.Table) (w : Worker) (label : String) : Option Command := do
  let f ← Parser.fragment (← w.fetch label)
  if let .whole dst src range _ := f then return ← compile (← residentContext table w dst src range) f
  compile (← infer table.objects w f) f

/-- Read the named operation from a C translation unit. Declarations,
    local types, field offsets, loop bounds and branches are inputs
    of the emitted C text. -/
def sourceCommand (u : TranslationUnit) (symbol label : String) : Option Command := do
  let worker ← locate u.definitions symbol
  operation (Declarations.prepare u.declarations) worker label

def step (u : TranslationUnit) (symbol label : String) (env : Inputs α) (m : Memory) :=
  (sourceCommand u symbol label).bind (Command.exec env m)

end Vive.C.Objects
