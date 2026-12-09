-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Compile
import Vive.Core.Native.ObjectC.Loads
import Vive.Core.Native.ScalarC.Emission
import Vive.Core.Typing.Operands
import Vive.Core.Native.ObjectC.Validation

namespace Vive.Core.Native.ObjectC
open Vive.C.Objects
open Reference.ObjectCodec (aligned concrete)
abbrev Op := ObjectOp Nat Arg

abbrev Geometric (l : ObjectShape.Layout) :=
  0 < l.size ∧ l.size < 2^64 ∧ 0 < l.alignment ∧ l.alignment < 2^64

abbrev Printable (s : ObjectShape) := aligned s ∧ concrete s

abbrev Subview (pr : ObjectShape.Projection) :=
  pr.count < 2^64 ∧ pr.offset+pr.count*pr.layout.size ≤ pr.parent.layout.size

/-- The object script covers layout and value access. Materialized loans and
    transfers of an initialized array prefix require a model of custody. -/
def Inspectable : Op → Prop
  | .beginPrefix .. | .openPrefix .. | .closePrefix .. | .pushPrefix .. | .popPrefix ..
  | .lend .. | .restore .. => False
  | .fill .. => True
  | .view _ _ _ _ l => Geometric l.layout
  | .read _ _ _ s | .write _ _ _ s => Printable s
  | .project _ _ _ pr => Printable pr.parent ∧ Subview pr

instance : Decidable (Inspectable op) := by unfold Inspectable; split <;> infer_instance

def types (e : Emitter) := Typing.env e.graph e.proc.decl default

def declared (e : Emitter) (t : Ty) : Option C.Objects.Layout := do
  let s ← (ObjectShape.ofType e.graph.records t).toOption
  return ⟨e.layout.ctype t,s.layout.size,s.layout.alignment,block s,e.layout.labels t⟩

/-- Operand types and declaration layouts come from the actual
    selected worker. Source and target shapes are checked against
    this environment independently of the statement parser. -/
def context (e : Emitter) (op : Op) : Option Context := do
  let ty := (types e).ty
  match op with
  | .beginPrefix .. | .openPrefix .. | .closePrefix .. | .pushPrefix .. | .popPrefix ..
  | .lend .. | .restore .. => none
  | .fill .. => return .fill
  | .view dst src _ _ opening =>
    let .view _ elem := ty (if opening.mode = .toBytes then src else dst) | none
    return .window (← declared e elem) (e.layout.ctype (ty dst))
  | .project dst src _ _ =>
    let .view _ elem := ty src | none
    return .project (← declared e elem) (e.layout.ctype (ty dst))
  | .read dst .. => return .read (← declared e (ty dst))
  | .write _ _ src _ => return .write (← declared e (ty src)) (← (ScalarC.homes e).place src)

def stage : ObjectShape → Option Storage
  | .scalar (.fp .binary32) => some (.integer ⟨false,.u32⟩)
  | .scalar (.fp .binary64) => some (.integer ⟨false,.u64⟩)
  | .scalar t => Storage.ofAtom (scalar t)
  | _ => none

inductive LoadMode where
  | whole | fields (selected : Std.HashSet Nat) | scalars

def copies (mode : LoadMode) (s : ObjectShape) : Copies :=
  match mode with
  | .whole => Copies.whole s.layout.size
  | .fields selected => fieldLoads s .root selected
  | .scalars => (block s).moves

def expected (h : ScalarC.Homes) (op : Op) (yes no : String) (mode : LoadMode) : Option Command := do
  match op with
  | .beginPrefix .. | .openPrefix .. | .closePrefix .. | .pushPrefix .. | .popPrefix ..
  | .lend .. | .restore .. => none
  | .fill dst src n => return .fill (← h.place dst) (← h.place src) n yes
  | .view dst src off count l =>
    return .window (← h.place dst) (← h.place src) (← h.arg off) (← h.arg count) l.layout.size l.layout.alignment l.mode yes no
  | .project dst src idx pr =>
    let g := Guard.mk ⟨← h.place src,← h.arg idx⟩ no
    return .project (← h.place dst) g pr.parent.layout.size (block pr.parent).checks pr.offset pr.count yes
  | .read dst src idx s =>
    let g := Guard.mk ⟨← h.place src,← h.arg idx⟩ no
    return .read (← h.place dst) g s.layout.size (copies mode s) (block s).checks yes
  | .write dst idx src s =>
    let g := Guard.mk ⟨← h.place dst,← h.arg idx⟩ no
    return .write (← h.place src) g s.layout.size (stage s) (block s).moves yes

/-- Index the static field offsets once. The comparison below checks the
    complete script, including every path, count and byte stride. -/
private def elementFields : Copies → Std.HashSet Nat → Std.HashSet Nat
  | .done, selected => selected
  | .loop _ (.step (.item pos ..) _ .done) next, selected =>
    elementFields next (selected.insert (pos.eval []))
  | .loop _ _ next, selected | .step _ _ next, selected => elementFields next selected

def loadModes (loads : Copies) : List LoadMode :=
  [.whole,.fields (elementFields loads {}),.scalars]

def matchCommand? (h : ScalarC.Homes) (op : Op) (yes no : String) (cmd : Command) :
    Option {mode // expected h op yes no mode = some cmd} :=
  let modes := match cmd with
    | .read _ _ _ loads .. => loadModes loads
    | _ => [.whole]
  modes.findSome? fun mode =>
    if eq : expected h op yes no mode = some cmd then some ⟨mode,eq⟩ else none

structure Certificate (e : Emitter) (op : Op) (yes no text : String) where
  ctx : Context
  command : Command
  mode : LoadMode
  typed : Typing.Object (types e) op
  format : Inspectable op
  profile : context e op = some ctx
  recovered : recover ctx text = some command
  agrees : expected (ScalarC.homes e) op yes no mode = some command

def certify? (e : Emitter) (op : Op) (yes no text : String) : Option (Certificate e op yes no text) := do
  if typed : Typing.Object (types e) op then
    if format : Inspectable op then
      match profile : context e op with
      | none => none
      | some ctx =>
        match recovered : recover ctx text with
        | none => none
        | some cmd =>
          let ⟨mode,agreement⟩ ← matchCommand? (ScalarC.homes e) op yes no cmd
          return ⟨ctx,cmd,mode,typed,format,profile,recovered,agreement⟩
    else none
  else none

def rendered (e : Emitter) (pc : Nat) (op : Op) (yes no : Nat) : Result String := do
  let stmt ← Instructions.emitOp e [] pc (.object op) yes no .ordinary
  return C.Statement.renderLines [stmt]

structure Emission (e : Emitter) (pc : Nat) (op : Op) (yes no : Nat) where
  text : String
  issued : rendered e pc op yes no = .ok text
  certificate : Certificate e op (C.label yes) (C.label no) text

def inspect? (e : Emitter) (pc : Nat) (op : Op) (yes no : Nat) : Option (Emission e pc op yes no) :=
  match h : rendered e pc op yes no with
  | .error _ => none
  | .ok text => do
    let cert ← certify? e op (C.label yes) (C.label no) text
    return ⟨text,h,cert⟩

end Vive.Core.Native.ObjectC
