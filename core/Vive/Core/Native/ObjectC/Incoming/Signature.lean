-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.HostEntry.Carrier
import Vive.Core.Native.ObjectC.Physical
import Vive.Core.Native.ObjectC.Incoming.State
import Vive.C.Objects.Incoming.Public

namespace Vive.Core.Native.ObjectC.Incoming
open Machine (Kind Scope)
open C.Objects.Public (Shape)
open C.Objects.Declarations (Registry)
open Reference.ObjectCodec (aligned)

structure Declared (rs : List Record) (reg : Registry) (ty : Ty) (name : String) (shape : ObjectShape) : Prop where
  compiled : ObjectShape.ofType rs ty = .ok shape
  representation : ABI.Physical reg name shape
  aligned : aligned shape

private def element (rs : List Record) (reg : Registry) (ty : Ty) (name : String) :
    Option {s // Declared rs reg ty name s} := do
  match h : ObjectShape.ofType rs ty with
  | .error _ => none
  | .ok s =>
    let actual ← ABI.physical reg name s
    if a : aligned s then return ⟨s,h,actual.down,a⟩ else none

/-- Public types are checked against both the original declaration
    and the worker's decoded physical home. The immutable input
    uses vv_slice, constructed directly from the pointer and count. -/
inductive Parameter (rs : List Record) (reg : Registry) : Ty → Kind → Bool → Shape → Prop where
  | number (h : stage (.scalar t) = some kind_) : Parameter rs reg t (.number kind_) false (.number kind_)
  | writer (h : Declared rs reg t name s) :
      Parameter rs reg (.view true t) (.view s.layout.size) false (.span true name s.layout.size s.layout.alignment)
  | reader (h : Declared rs reg t name s) :
      Parameter rs reg (.slice t) (.incoming s false) true (.span false name s.layout.size s.layout.alignment)

def parameter (rs : List Record) (reg : Registry) : (ty : Ty) → (k : Kind) → (input : Bool) → (p : Shape) →
    Option (PLift (Parameter rs reg ty k input p))
  | t,k,false,.number num =>
    if h : stage (.scalar t) = some num ∧ k = .number num then some ⟨h.2.symm ▸ Parameter.number h.1⟩ else none
  | .view true t,k,false,.span true name width align => do
    let ⟨s,decl⟩ ← element rs reg t name
    if h : k = .view s.layout.size ∧ width = s.layout.size ∧ align = s.layout.alignment then
      return ⟨by obtain ⟨rfl,rfl,rfl⟩ := h; exact .writer decl⟩
    none
  | .slice t,k,true,.span false name width align => do
    let ⟨s,decl⟩ ← element rs reg t name
    if h : k = .incoming s false ∧ width = s.layout.size ∧ align = s.layout.alignment then
      return ⟨by obtain ⟨rfl,rfl,rfl⟩ := h; exact .reader decl⟩
    none
  | _,_,_,_ => none

/-- Each public slot is initialized from a caller argument. -/
abbrev supplied (s : Slot) := s.live && !s.hostEdit

abbrev Argument (rs : List Record) (reg : Registry) (ctx : Scope) (q : Proc) (w : C.Objects.Incoming.Header) (i : Nat) :=
  supplied q.args[i]! ∧ Parameter rs reg q.args[i]!.ty (ctx.kind i) (w.slices.contains i) (C.Objects.Public.param w.parameters i)

def signature (rs : List Record) (reg : Registry) (ctx : Scope) (q : Proc) (w : C.Objects.Incoming.Header) :=
  q.args.length = w.parameters.length ∧ C.Objects.Public.destinations w.parameters = [] ∧
  ∀ i ∈ List.range q.args.length, Argument rs reg ctx q w i

def readSignature (rs : List Record) (reg : Registry) (ctx : Scope) (q : Proc) (w : C.Objects.Incoming.Header) :
    Option (PLift (signature rs reg ctx q w)) := do
  if size : q.args.length = w.parameters.length ∧ C.Objects.Public.destinations w.parameters = [] then
    let check (i : Nat) : Certification.Result (PLift (Argument rs reg ctx q w i)) := do
      let some item := parameter rs reg q.args[i]!.ty (ctx.kind i) (w.slices.contains i) (C.Objects.Public.param w.parameters i)
        | throw ⟨q.name,none,"incompatible incoming object type"⟩
      if live : supplied q.args[i]! then return ⟨live,item.down⟩
      throw ⟨q.name,none,"expected a scalar value, slice or editable view"⟩
    let all ← (Certification.all check (List.range q.args.length)).toOption
    return ⟨size.1,size.2,all.down⟩
  none

end Vive.Core.Native.ObjectC.Incoming
