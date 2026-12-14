-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ValueType

namespace Vive.Core

structure Field where
  name : String
  ty : Ty
  location : Option String := none
  isOrderField : Bool := false
  deriving Repr, Inhabited

/-- Geometry and non-unwinding destruction granted by the host's concrete Rust
    type artifact. Source text cannot supply this capability. -/
structure HostOwnedBinding where
  typeIdentity : String
  size : Nat
  alignment : Nat
  dropSymbol : String
  deriving Repr, Inhabited

/-- Uses that need no runtime method or destructor. Each can be exported independently. -/
inductive ValueUse where
  | duplicate | forget | share
  deriving BEq, DecidableEq, Repr, Inhabited

def ValueUse.spelling : ValueUse → String
  | .duplicate => "copy"
  | .forget => "forget"
  | .share => "share"

/-- A nominal resident selects both sides of its storage contract. -/
structure StorageAllocator where
  allocate : String
  release : String
  deriving BEq, Repr, Inhabited

inductive MethodMode where
  | input | output | edit
  deriving DecidableEq, Hashable, Repr, Inhabited

abbrev MethodSlots := List (Ty × MethodMode)

structure Record where
  name : String
  fields : List Field
  params : List String := []
  origin : String := ""
  isPrivate : Bool := false
  isResource : Bool := false
  isHostOwned : Bool := false
  isHostView : Bool := false
  hostBinding : Option HostOwnedBinding := none
  /-- The declaring module permits this sealed value to cross a worker boundary. -/
  mobile : Bool := false
  /-- Fields clients may project through a shared reference to a private record. -/
  readableFields : List String := []
  /-- A sibling file explicitly authorized to use this product layout. -/
  peer : Option String := none
  issuedIn : Option String := none
  /-- An owned local record can require an exact shared view for its lifetime. -/
  anchor : Option Ty := none
  /-- A scoped wrapper owns the position for this specific field of its root. -/
  anchorField : Option String := none
  /-- Fields that carry two independently scoped positions, in root order. -/
  pairedFields : Option (String × String) := none
  derives : List ValueUse := []
  /-- Variant cases partition the declared fields in order. A product has no cases. -/
  cases : List (String × Nat) := []
  openCases : Bool := false
  /-- A borrowed open interface is opaque to Vive storage. The C ABI
      exposes these ordered callback slots through one shared table. -/
  vtable : List (String × MethodSlots) := []
  reprC : Bool := false
  alignment : Option Nat := none
  allocator : Option StorageAllocator := none
  disposer : Option String := none
  /-- The file and local name of a private disposal worker. -/
  privateDisposer? : Option (String × String) := none
  /-- The declaring module's empty constructor and its scalar overrides. -/
  emptyValue? : Option (List (String × Int)) := none
  deriving Repr, Inhabited

def Record.isScoped (r : Record) : Bool := r.anchor.isSome || r.pairedFields.isSome

def Record.fieldsAt (r : Record) (args : List Ty) : List Field :=
  let bindings := r.params.zip args
  r.fields.map fun f => { f with ty := f.ty.subst bindings }

/-- A layout without type arguments can reuse its declared fields on every projection. -/
@[inline] private def Record.specializedFields (r : Record) (args : List Ty) : List Field :=
  if args.isEmpty then r.fields else r.fieldsAt args

@[csimp] private theorem Record.fieldsAt_eq : Record.fieldsAt = Record.specializedFields := by
  funext r args
  cases args <;> simp [specializedFields, fieldsAt, Ty.subst_empty]

/-- The same field indices describe the checker, the reference payload and the native union. -/
def Record.caseFields (r : Record) (args : List Ty) (tag : Nat) : List (Field × Nat) :=
  let first := ((r.cases.take tag).map Prod.snd).sum
  (((r.fieldsAt args).drop first).take (r.cases[tag]!.2)).zipIdx first

/-- A host value has no source representation. Only the declaring module can open
    private records and resources. -/
def Record.canOpenFrom (r : Record) (origin : Option String) : Bool :=
  !r.isHostOwned && r.vtable.isEmpty && (!(r.isPrivate || r.isResource) || origin == some r.origin)

def Record.canReadFieldFrom (r : Record) (origin : Option String) (field : String) : Bool :=
  r.canOpenFrom origin || (!r.isHostOwned && r.readableFields.contains field)

/-- A family can declare a callable in a file that did not author it.
    An additional layout permission requires both identities to agree. -/
structure LayoutSite where
  file : String
  issuedIn : Option String := none

instance : Coe String LayoutSite := ⟨fun file => {file}⟩

def Record.layoutSite (r : Record) : LayoutSite := ⟨r.origin,r.issuedIn⟩

def LayoutSite.grants (owner : LayoutSite) (peer : Option String) (user : LayoutSite) :=
  peer == some user.file && user.issuedIn == some user.file && owner.issuedIn == some owner.file

def Record.layoutAuthority (r : Record) (site : LayoutSite) :=
  if r.layoutSite.grants r.peer site && !r.isResource && !r.isHostView &&
      r.cases.isEmpty && r.allocator.isNone && r.disposer.isNone then r.origin else site.file

abbrev Record.canOpenAt (r : Record) (site : LayoutSite) := r.canOpenFrom (some (r.layoutAuthority site))
abbrev Record.canReadFieldAt (r : Record) (site : LayoutSite) := r.canReadFieldFrom (some (r.layoutAuthority site))

def Record.hasOrderProjection (r : Record) : Bool := r.fields.any (·.isOrderField)

def Record.orderFieldsAt (r : Record) (args : List Ty) : List Field :=
  let fields := r.fieldsAt args
  if r.hasOrderProjection then fields.filter (·.isOrderField) else fields

end Vive.Core
