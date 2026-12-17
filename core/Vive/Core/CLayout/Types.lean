import Vive.Core.TypeLabel
import Vive.Analysis.NameIndex
import Vive.Core.IR.TypeNames
import Vive.C.Objects.Labels
import Vive.C.Objects.Form
import Vive.Core.Foreign.Parameters
import Vive.Analysis.Postorder
import Vive.Analysis.Indexed.Tables
import Vive.Core.Requirements.Structural
import Vive.HostView.ABI
import Vive.Core.IR.Program
import Vive.Core.StorageProvider

namespace Vive.Core.Native

def concreteFields (p : Checked) (t : Ty) : Result (List Field) := do
  let .named name args := t | throw "expected a concrete record instance"
  let some r := p.findRecord? name | throw ("unknown value record: " ++ name)
  if r.isHostOwned then throw s!"opaque host type '{name}' has no concrete fields"
  return r.fieldsAt args

/-- An edited or borrowed store is opaque to its table. A transfer
    brings the element type and its disposer into the linked package. -/
def methodLayout? (slot : Ty × MethodMode) : Option Ty :=
  if Foreign.isStore slot.1.referent then Foreign.transferStore? slot else some slot.1

/-- All inline checks share whether the graph contains an owned host. -/
abbrev embedding (rs : List Record) : TypeQuery (Ty.embedsHostOwned rs) := ⟨_,rfl⟩

private def embeddingQuery (rs : List Record) : TypeQuery (Ty.embedsHostOwned rs) :=
  if found : (rs.findM? (m := Id) (·.isHostOwned)).isSome then ⟨_,rfl⟩ else
    ⟨fun _ => false, by
      funext t
      simp only [Ty.embedsHostOwned, Bool.eq_false_iff.mpr found, Bool.and_false, Bool.false_and]⟩

@[csimp] private theorem embedding_eq : embedding = embeddingQuery :=
  funext fun rs => Subtype.ext (embeddingQuery rs).property.symm

@[inline] def recordDependencies (records : List Record) (name : String) (args : List Ty)
    (record : Record) (owns : TypeQuery (Ty.embedsHostOwned records) := ⟨_,rfl⟩) : Result (List Ty) := do
  if record.isHostOwned then
    unless record.hostBinding.isSome do throw s!"opaque host type '{name}' needs an explicit host grant"
    return []
  let fields := record.fieldsAt args
  if fields.any (fun f => owns.val f.ty) then
    throw s!"{(Ty.named name args).spelling}: first host profile rejects inline opaque record fields"
  return fields.map (·.ty) ++ record.vtable.flatMap (fun (_,slots) => slots.filterMap methodLayout?)

def typeDependencies (p : Checked) (t : Ty)
    (find := fun n => p.records.find? (·.name == n))
    (owns : TypeQuery (Ty.embedsHostOwned p.records) := ⟨_,rfl⟩) : Result (List Ty) := do
  match t with
  | .var n => throw ("unresolved native type parameter: " ++ n)
  | .arrayPrefix n e => return [.array n e]
  | .named name args =>
    let some record := find name | throw s!"unknown record '{name}'"
    recordDependencies p.records name args record owns
  | other => return other.inner?.toList

/-- An always-initialized cell leaves null available for the empty arm
    of a private two-case sum. Follow only fields with guaranteed occupancy. -/
private def niches (records : List Record) (types : List Ty) : Std.HashMap Ty (Nat × String) := Id.run do
  if !types.any (· matches .cell _) then return {}
  let names := Record.byName records
  let mut pointers : Std.HashMap Ty (List String) := {}
  let mut found := {}
  for t in types do
    match t with
    | .cell _ => pointers := pointers.insert t [".data"]
    | .array _ e =>
      if let some tail := pointers[e]? then pointers := pointers.insert t (".data[0]" :: tail)
    | .named n args =>
      let some r := names[n]? | continue
      if r.reprC || r.isHostOwned || !r.vtable.isEmpty then continue
      let path := fun (fields : List (Field × Nat)) => fields.findSome? fun (f,i) =>
        pointers[f.ty]?.map (fun tail => (".f" ++ toString i) :: tail)
      if r.cases.isEmpty then
        if let some p := path (r.fieldsAt args).zipIdx then pointers := pointers.insert t p
      else if r.cases.length == 2 then
        for k in [0,1] do
          if (r.caseFields args (1-k)).isEmpty then
            if let some p := path (r.caseFields args k) then found := found.insert t (k,String.join p)
    | _ => pure ()
  return found

/-- Addresses supplied by a linked package to one C or C++ header. -/
structure HeaderImports where
  symbol : String
  stores : List Ty
  workers : List (String × Nat)

def workerParams (arity : Nat) :=
  String.intercalate ", " ("struct vive_row *const *" :: List.replicate arity "void *")

private def typeNumbers (xs : List Ty) : {get // get = fun t => xs.idxOf t} :=
  let slots := Analysis.Indexed.firstPositions xs id
  let n := xs.length
  ⟨fun t => slots[t]?.getD n, by
    funext t
    simp [slots,n,Analysis.Indexed.firstPositions_eq,List.idxOf,List.findIdx_eq_getD_findIdx?]⟩

/-- C object names stay identical in worker layouts, exported headers
    and foreign provider declarations. -/
def objectName : Ty → String
  | .boolean => "bool"
  | .integer d => d.storage.rep.ctype
  | .octet => "uint8_t"
  | .fp .binary32 => "uint32_t"
  | .word | .fp .binary64 => "uint64_t"
  | t => "vv_obj_" ++ Naming.exposed (Naming.typeLabel t)

structure Layout where
  types : List Ty
  /-- Private type and disposer names use the first position in this unit. -/
  numbers := Thunk.mk fun _ => typeNumbers types
  hosts : List (Ty × HostOwnedBinding) := []
  hostViews : List Record := []
  /-- Explicit C products and elements whose storage needs aligned allocation. -/
  products : Std.HashMap String Record := {}
  aligned : Std.HashSet Ty := {}
  allocators : List (String × StorageAllocator) := []
  disposers : List (String × Nat) := []
  storageOrigins : List String := []
  namePrefix : String := "vv_"
  recursiveDrops : Bool := false
  nullable : Std.HashMap Ty (Nat × String) := {}
  runStores : List Ty := []
  separate : Bool := false
  viewABI : HostView.ABI := .direct none
  publicHosts : Bool := false
  imports? : Option HeaderImports := none
  productLabels : Std.HashMap Ty C.Objects.Labels := {}
  /-- Published names for canonical nominal types. -/
  productAliases : Std.HashMap String (List String) := {}
  productNames := TypeQuery.memo types id (· matches .array .. | .named ..) objectName
  privateIds := TypeQuery.memo types id (!·.isScalar) fun t => Vive.Identifier.component (Naming.typeLabel t)

/-- External callers share host record names even when each worker has a private prefix. -/
def Layout.hostPrefix (l : Layout) := if l.publicHosts then "vv_" else l.namePrefix

/-- A function pointer's physical ABI, shared by the header and host bindings. -/
structure Object.Callback where
  name : String
  arguments : List String

def Object.Callback.result := "bool"

inductive Object.Members
  | product (form : C.Objects.Declarations.Form)
  | table (methods : List Object.Callback) (aliases : List (String × String))

/-- The C portion of a public declaration and its ordered members. -/
structure Object.PublicType where
  ty : Ty
  members : Members
  body : String

/-- Identical named fragments can be shared across host entries. -/
structure Object.Declaration where
  text : String
  name : Option String := none
  aliasOf : Option String := none
  publicType? : Option PublicType := none

def Object.Declaration.named (name text : String) : Object.Declaration :=
  {text, name := some name}

def Object.Declaration.typedef (name target : String) (helpers : List String := []) : Object.Declaration :=
  {text := String.intercalate "\n" (s!"typedef {target} {name};" :: helpers), name := some name, aliasOf := some target}

/-- Keep canonical arguments and offer the public spelling of a whole instance.
    Arrays inherit each spelling of their element, including nested arrays. -/
def Layout.aliasTypes (l : Layout) : Ty → List Ty
  | .array n elem => (l.aliasTypes elem).map (.array n)
  | .named n args =>
    let labels := (l.productAliases.getD n []).mergeSort (· <= ·)
    if labels.isEmpty then [] else
    let exposed := args.map (Ty.mapNames fun key => (l.productAliases.getD key []).head?.getD key)
    let forms := if exposed == args then [args] else [exposed, args]
    forms.flatMap fun ts => labels.map fun label => .named label ts
  | _ => []

def Layout.labels (l : Layout) (ty : Ty) : C.Objects.Labels :=
  if l.productLabels.isEmpty then .indexed else l.productLabels.getD ty.referent .indexed

def Layout.field (l : Layout) (ty : Ty) (i : Nat) := (l.labels ty).field i

def reachableTypes (p : Checked) (roots : List Ty) : Result (List Ty) := do
  return (← Analysis.Postorder.ofRoots roots (typeDependencies p)).1

theorem reachableTypes_congr {p q : Checked} (same : p.records = q.records) : reachableTypes p roots = reachableTypes q roots := by
  have children : typeDependencies p = typeDependencies q := by
    funext t
    unfold typeDependencies
    rw [same]
  unfold reachableTypes
  rw [children]

/-- Check shared field types once. A refused traversal leaves individual
    types to be checked, including those whose layouts already suffice. -/
def withDisposers (rs : List Record) (types : List Ty) (known : Ty → Bool)
    (step := Ty.dropStep rs) : List Ty :=
  if types.all known then types else
  if !types.tail.isEmpty && (Analysis.Reachable.extendFromRoots types (ParamStep.children step) {}).isOk then
    types
  else types.filter fun t => known t || (t.collectParams step).isSome

/-- Indexed cell types whose membership metadata can be observed through a
    native argument, including an owning record or a reference to one. -/
def exposedSlotTypes (p : Checked) (roots : List Ty) : Result (List Ty) := do
  return (← reachableTypes p roots).filterMap fun | .slots elem => some elem | _ => none

/-- A pointer to a tagged interface needs only its forward declaration.
    Inline fields and references to other types need the child's definition. -/
def declarationDependencies (p : Checked) (t : Ty) : Result (List Ty) :=
  if Foreign.sharedInterface p.findRecord? t then .ok [] else
  match t with
  | .array .. | .arrayPrefix .. | .named .. | .ref _ => typeDependencies p t
  | _ => .ok []

private def alignedTypes (find : String → Option Record) (types : List Ty) : Std.HashSet Ty := Id.run do
  let mut aligned : Std.HashSet Ty := {}
  for t in types do
    match t with
    | .array _ elem | .arrayPrefix _ elem => if aligned.contains elem then aligned := aligned.insert t
    | .named name args =>
      if let some r := find name then
        if r.alignment.isSome || (r.fieldsAt args).any (fun f => aligned.contains f.ty) then
          aligned := aligned.insert t
    | _ => pure ()
  return aligned

def Layout.fromTypes (p : Checked) (types : List Ty) (cyclic : Bool)
    (names := Analysis.NameIndex.first Record.name p.records) : Layout :=
  let find := names.get
  let binding : Ty → Option HostOwnedBinding
    | .named n [] => (find n).bind (·.hostBinding)
    | _ => none
  let hosts := types.filterMap fun t => (binding t).map (t,·)
  let hostViews := HostView.schema p.records types
  let products := Record.byName (p.records.filter (fun r => r.reprC || !r.vtable.isEmpty))
  let aligned := alignedTypes find types
  let providers := StorageProvider.select p.records types
  let allocators := providers.filterMap fun
    | (r, .pool a) => some (r.name, a)
    | _ => none
  let disposers := providers.filterMap fun
    | (r, .dispose symbol) => some (symbol, r.fields.length)
    | _ => none
  { types, hosts, hostViews, products, aligned, allocators, disposers,
    storageOrigins := StorageProvider.hostOrigins providers, recursiveDrops := cyclic, nullable := niches p.records types }

def Layout.make (p : Checked) (roots : List Ty) : Result Layout := do
  let names := Analysis.NameIndex.first Record.name p.records
  let owns := embedding p.records
  let (types,cyclic) ← Analysis.Postorder.ofRoots roots (fun t => typeDependencies p t names.get owns)
  if cyclic then
    let (declarations,inlineCycle) ← Analysis.Postorder.ofRoots types (declarationDependencies p)
    if inlineCycle then throw "recursive inline native layout"
    return fromTypes p declarations true names
  return fromTypes p types false names

def Layout.hostBinding (l : Layout) (t : Ty) : Option HostOwnedBinding :=
  (l.hosts.find? fun pair => pair.1 == t).map Prod.snd

def Layout.typeId (l : Layout) (t : Ty) :=
  if l.separate then l.privateIds.val t else toString (l.numbers.get.val t)

/-- An array of private worker values belongs to that worker's C namespace.
    Only arrays over public object types can share a declaration across roots. -/
def Layout.isPublicObject (l : Layout) : Ty → Bool
  | .array _ e => l.isPublicObject e
  | .named name _ => l.products.contains name
  | t => t.isScalar

def Layout.cProduct? (l : Layout) : Ty → Option Record
  | .array _ e => l.cProduct? e
  | .named n _ => (l.products[n]?).filter (·.reprC)
  | _ => none

/-- These products can share field traversals across roots. -/
def Layout.nestedProduct (l : Layout) (t : Ty) :=
  (l.cProduct? t).any fun r => (t matches .array ..) || r.fields.any (!·.ty.isScalar)

/-- A public object or runtime carrier has the same C name in every unit
    that imports it. Private layouts get a name in the worker's namespace. -/
@[inline] def Layout.sharedType? (l : Layout) : Ty → Option String
  | .owner => some "vv_owner"
  | .span => some "vv_span"
  | .slice _ => some "vv_slice"
  | .view w _ | .packedBytes w _ => some (if w then "vv_mutbytes" else "vv_bytes")
  | .bytes => some "vv_bytes"
  | .mutbytes => some "vv_mutbytes"
  | .buf _ => some "vv_buffer"
  | .compact _ => some "vv_compact"
  | .slots _ | .destinations _ => some "vv_slots"
  | .destination _ => some "size_t"
  | .host _ | .cell _ | .ref _ | .arrayPrefix .. => none
  | t@(.array ..) | t@(.named ..) => if l.isPublicObject t then some (l.productNames.val t) else none
  | t => some (objectName t)

def Layout.ctype (l : Layout) (t : Ty) : String :=
  match l.sharedType? t with
  | some name => name
  | none => match t with
    | .host h => l.viewABI.ctype l.hostPrefix h
    | .cell _ => l.namePrefix ++ "cell_" ++ l.typeId t
    | .ref _ => l.namePrefix ++ "ref_" ++ l.typeId t
    | _ => l.namePrefix ++ "type_" ++ l.typeId t

def Layout.tag (l : Layout) (t : Ty) (place : String) : String :=
  match l.nullable[t]? with
  | none => place ++ ".tag"
  | some (tag,path) => "(unsigned)(" ++ place ++ path ++ (if tag == 1 then " != NULL)" else " == NULL)")

def Layout.setTag (l : Layout) (t : Ty) (tag : Nat) (place : String) : String :=
  match l.nullable[t]? with
  | none => place ++ ".tag = " ++ toString tag ++ "; "
  | some (full,path) => if tag == full then "" else place ++ path ++ " = NULL; "

def Layout.typedCell (l : Layout) (elem : Ty) (store index : String) (readOnly : Bool := false) : String :=
  "((" ++ (if readOnly then "const " else "") ++ l.ctype elem ++ " *)" ++ store ++ ".data)[" ++ index ++ "]"

/-- Move a checked value into vacant storage. A prefix transfers only
    the initialized cells. Opaque storage preserves its bytes. -/
def Layout.transfer (l : Layout) (t : Ty) (dst src : String) : String :=
  if dst == src then ""
  else if t matches .arrayPrefix .. then
    s!"{dst}.len = {src}.len; memcpy({dst}.f0.data, {src}.f0.data, {src}.len * sizeof(*{src}.f0.data));"
  else if (l.hostBinding t).isSome then
    "memcpy(&(" ++ dst ++ "), &(" ++ src ++ "), sizeof(" ++ l.ctype t ++ "));"
  else dst ++ " = " ++ src ++ ";"

def Layout.allocator? (l : Layout) : Ty → Option StorageAllocator
  | .named n _ => l.allocators.lookup n
  | _ => none

def Layout.allocatorName (l : Layout) (a : StorageAllocator) :=
  l.namePrefix ++ "pool_" ++ Identifier.component a.allocate ++ Identifier.component a.release

def Layout.layoutAllocator (l : Layout) (elem : Ty) :=
  (l.allocator? elem).isSome || (l.hostBinding elem).isSome || l.aligned.contains elem

def Layout.storeArgs (l : Layout) (elem : Ty) : String :=
  let allocator := match l.allocator? elem with
    | some a => l.allocatorName a
    | none =>
      let symbols := if (l.hostBinding elem).isSome then "vive_host_" else "vv_rt_object_"
      "(vv_storage_allocator){" ++ symbols ++ "allocate, " ++ symbols ++ "deallocate}"
  ", sizeof(" ++ l.ctype elem ++ ")" ++
    (if l.layoutAllocator elem then ", _Alignof(" ++ l.ctype elem ++ "), " ++ allocator else "")

def Layout.slotFunction (l : Layout) (elem : Ty) (operation : String) : String :=
  "vv_slots_" ++ operation ++ (if l.runStores.contains elem then "_runs" else "")

def Layout.storeFunction (l : Layout) (elem : Ty) (operation : String) : String :=
  (if l.layoutAllocator elem then "vv_host_" else "vv_") ++ operation

def Layout.storeFree (l : Layout) (elem : Ty) (indexed : Bool) (place : String) : String :=
  l.storeFunction elem (if indexed then "slots_free" else "buffer_free") ++ "(" ++ place ++
    (if l.layoutAllocator elem then l.storeArgs elem else "") ++ ");"

def Layout.cellFree (l : Layout) (elem : Ty) (ptr : String) : String :=
  l.storeFree elem false ("&(vv_buffer){" ++ ptr ++ ", 1, 1}")

/-- Exchange record fields individually so a large temporary aggregate does not
    force a memory round trip. This lowers one checked transfer, not a loop. -/
partial def Layout.exchange (l : Layout) (p : Checked) (t : Ty) (left right : String)
    (unchanged : Std.HashSet Nat := {}) : Result String := do
  if (l.hostBinding t).isSome then
    return "if (&(" ++ left ++ ") != &(" ++ right ++ ")) { " ++ l.ctype t ++ " old; " ++
      l.transfer t "old" left ++ " " ++ l.transfer t left right ++ " " ++ l.transfer t right "old" ++ " }"
  let scalar := fun ty x y =>
    -- Expose the pointer to help Clang keep the owner snapshot in registers.
    -- The whole assignment also carries the optional observation fields.
    let address := if t matches .owner then "old.data = (" ++ x ++ ").data; " else ""
    "{ " ++ ty ++ " old = " ++ x ++ "; " ++ address ++ x ++ " = " ++ y ++ "; " ++ y ++ " = old; }"
  let fields := fun (members : List (String × String)) =>
    String.intercalate " " <| members.map fun (name, ty) =>
      scalar ty ("(" ++ left ++ ")." ++ name) ("(" ++ right ++ ")." ++ name)
  match t with
  | .named n _ =>
    if (p.findRecord? n).any (!·.cases.isEmpty) then
      return scalar (l.ctype t) left right
    let changed := (← concreteFields p t).zipIdx.filter fun (_,i) => !unchanged.contains i
    let fields ← changed.mapM fun (f,i) =>
      let name := l.field t i
      l.exchange p f.ty ("(" ++ left ++ ")." ++ name) ("(" ++ right ++ ")." ++ name)
    return String.intercalate " " fields
  | .buf _ => return fields [("data", "void *"), ("len", "size_t"), ("cap", "size_t")]
  | .slots _ => return fields [("data", "void *"), ("used", "unsigned char *"), ("len", "size_t"), ("cap", "size_t")]
  | .span => return fields [("data", "const uint64_t *"), ("len", "size_t")]
  | .bytes | .packedBytes false _ => return fields [("data", "const uint8_t *"), ("len", "size_t")]
  | .mutbytes | .packedBytes true _ => return fields [("data", "uint8_t *"), ("len", "size_t")]
  | .slice _ => return fields [("data", "const void *"), ("len", "size_t")]
  | .compact elem =>
    let storage ← l.exchange p (.buf elem) ("(" ++ left ++ ").storage") ("(" ++ right ++ ").storage")
    return storage ++ " " ++ fields [("kept", "size_t"), ("read", "size_t")]
  | _ =>
    return scalar (l.ctype t) left right

def Layout.importedDrop? (l : Layout) (t : Ty) : Option String := do
  let impl ← l.imports?
  let i ← impl.stores.idxOf? t
  return s!"{impl.symbol}.drop{i}"

def Layout.dropName (l : Layout) (t : Ty) : String :=
  match l.importedDrop? t with
  | some field => field
  | none => l.namePrefix ++ "drop_" ++ toString (l.numbers.get.val t)

/-- A vacant source is never subsequently read, so moving only transfers the
    descriptor. Only a checked explicit drop calls one of these functions. -/
@[inline] def Layout.dropAt (l : Layout) (t : Ty) (place : Unit → String) : String :=
  if let some host := l.hostBinding t then host.dropSymbol ++ "(&(" ++ place () ++ "));" else
  match t with
  | .host _ | .boolean | .word | .octet | .integer _ | .fp _ | .span | .bytes | .mutbytes | .packedBytes .. | .view .. | .ref _ | .slice _ => ""
  | .owner => "vv_owner_drop(&(" ++ place () ++ "));"
  | _ => l.dropName t ++ "(&(" ++ place () ++ "));"

def Layout.drop (l : Layout) (t : Ty) (place : String) : String :=
  l.dropAt t fun _ => place

end Vive.Core.Native
