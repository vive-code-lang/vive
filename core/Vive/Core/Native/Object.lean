-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Unique
import Vive.Core.CLayout
import Vive.Core.IR.ObjectQueries
import Vive.Core.Foreign.Parameters
import Vive.Core.HostEntry.Carrier
import Vive.Core.Native.Integer

namespace Vive.Core.Native.Object

def rustType : Ty → String
  | .word | .fp .binary64 => "u64"
  | .octet => "u8" | .integer d => d.storage.rep.spelling
  | .fp .binary32 => "u32" | .boolean => "bool"
  | t => objectName t

private def rustInterface (find : String → Option Record) (t : Ty) (methods : List (String × MethodSlots)) : String :=
  let name := objectName t
  let table := tableName name
  let transfer := "vv_transfer_" ++ name
  let reader := "vv_reader_" ++ name
  let element := fun (ty : Ty) => if ty == .bytes || Foreign.isStore ty then "core::ffi::c_void" else rustType ty
  let fields := methods.map fun (member,slots) =>
    let args := slots.flatMap fun slot => match Foreign.tableParam find slot with
      | .readBytes => ["*const u8","usize"]
      | .writeBytes => ["*mut u8","usize"]
      | .ownerRead _ => [reader]
      | .objectRef e => ["*const " ++ rustType e]
      | .objectSlice e => ["*const " ++ element e,"usize"]
      | .objectOut (.slice e) => ["*mut *const " ++ element e,"*mut usize"]
      | .objectOut (.ref e) =>
        if (Foreign.privateCarrier? find slot).isSome then ["*mut core::ffi::c_void"]
        else ["*mut *const " ++ element e]
      | .objectView e => ["*mut " ++ rustType e,"usize"]
      | .ownerIn _ => [transfer]
      | .ownerOut _ => ["*mut core::ffi::c_void"]
      | .objectEdit t => ["*mut " ++ if Foreign.isStore t || Foreign.privateObject find t then "core::ffi::c_void" else rustType t]
      | .objectOut _ | .wordOut => ["*mut " ++ rustType slot.1]
      | _ => [rustType slot.1]
    let params := String.intercalate ", " ("*const core::ffi::c_void" :: args)
    "pub call_" ++ member ++ ": unsafe extern \"C\" fn(" ++ params ++ ") -> bool,"
  let carrier := if methods.any (fun (_,slots) => slots.any (Foreign.takesOwner find)) then
      "#[repr(C)] pub struct " ++ transfer ++
        " { pub store: *mut core::ffi::c_void, pub drop: unsafe extern \"C\" fn(*mut core::ffi::c_void) }\n"
    else ""
  let arg := if methods.any (fun (_,slots) => slots.any (fun slot => (Foreign.readerInput? find slot).isSome)) then
      "#[repr(C)] pub struct " ++ reader ++
        " { pub value: *const core::ffi::c_void, pub domain: *const core::ffi::c_void }\n"
    else ""
  arg ++ carrier ++ "#[repr(C)] pub struct " ++ table ++ " { " ++ String.intercalate " " fields ++ " }\n" ++
  "#[repr(C)] pub struct " ++ name ++ " { pub state: *const core::ffi::c_void, pub vtable: *const " ++ table ++ " }"

private def rustDeclaration (p : Checked) (l : Layout) (t : Ty) : Result String := do
  let (repr,fields) ← match t with
    | .array n elem => pure ("C", [s!"pub data: [{rustType elem}; {n}],"])
    | .named name args => do
      let some r := l.products[name]? | throw s!"unknown product {name}"
      if !r.vtable.isEmpty then return rustInterface (RecordIndex.forMethods p.records r.vtable).val t r.vtable
      let align := r.alignment.elim "" fun a => s!", align({a})"
      let fields := (r.fieldsAt args).map fun f =>
        let label := if Identifier.valid f.name then f.name else Identifier.component f.name
        s!"pub field_{label}: {rustType f.ty},"
      pure ("C" ++ align, if fields.isEmpty then ["pub unused: u8,"] else fields)
    | _ => throw "expected an inline object"
  return "#[allow(non_camel_case_types)] #[repr(" ++ repr ++ ")] pub struct " ++
    l.productNames.val t ++ " { " ++ String.intercalate " " fields ++ " }"

private def elementChecks (i count : String) (body : List String) : List String :=
  if body.isEmpty then [] else
    [s!"for (size_t {i}=0; {i}<{count}; ++{i}) " ++ "{ " ++ String.intercalate " " body ++ " }"]

/-- A product can need no checks as a C value but still contain booleans
    that require validation when read as raw storage. -/
abbrev Checks := StateM (Std.HashSet (Ty × Bool))

/-- An array needs a loop only if its innermost element needs validation. -/
private def needsField (raw : Bool) (done : Std.HashSet (Ty × Bool)) : Ty → Bool
  | .array _ elem => needsField raw done elem
  | t@(.named ..) => done.isEmpty || !done.contains (t,raw)
  | .integer _ => true
  | .boolean => raw
  | _ => false

/-- At natural alignment, equal fields concatenate without padding. -/
private partial def rangeCells? (l : Layout) (count : Nat) : Ty → Option (Nat × IntDomain)
  | .array n t => rangeCells? l (count*n) t
  | .named name args => do
    let r ← l.products[name]?
    guard (r.isCProduct && r.alignment.isNone)
    let f :: rest := r.fieldsAt args | none
    guard (rest.all (·.ty == f.ty))
    rangeCells? l (count*(rest.length+1)) f.ty
  | t => t.intDomain?.map (count, ·)

/-- At the first invalid lane neither difference has borrowed from a
    lower lane. When the interval fits in half the representation,
    either high bit detects failure. Otherwise both must be set. -/
private def packedRanges? (l : Layout) (fields : List Field) (x failure : String)
    (depth : Nat) : Option (List String) := do
  let f :: rest@(_ :: _) := fields | none
  guard (rest.all (·.ty == f.ty))
  let (n,d) ← rangeCells? l fields.length f.ty
  if d.unrestricted then return []
  let width := d.rep.bits
  let bytes := n * (width/8)
  guard (width ≤ 16 && bytes ≥ 8 && d.lo ≤ d.hi)
  let half := 2^(width-1)
  let scale := (2^64-1) / (2^width-1)
  let bits := fun (v : Nat) => s!"UINT64_C({v*scale})"
  let lo := bits (d.lo - d.rep.lower).toNat
  let hi := bits (d.hi - d.rep.lower).toNat
  let high := bits half
  let bias := if d.rep.signed then s!" z ^= {high};" else ""
  let op := if (d.hi-d.lo).toNat < half then "|" else "&"
  let i := s!"i{depth}"
  -- An incomplete last word can reread earlier lanes without touching padding.
  let offset := if bytes % 8 == 0 then s!"8*{i}" else s!"({i} == {bytes/8} ? {bytes-8} : 8*{i})"
  return elementChecks i (toString ((bytes+7)/8)) [
    s!"uint64_t z; (memcpy)(&z, (const unsigned char *)&({x}) + {offset}, 8);{bias}",
    s!"if (((z - {lo}) {op} ({hi} - z)) & {high}) {failure}"]

/-- Only the active arm is readable. -/
private partial def fieldChecks (l : Layout) (p : Checked) (t : Ty) (x failure : String)
    (depth : Nat) (raw : Bool) : Checks (List String) := do
  match t with
  | .integer d => return (Integer.invalid d.storage x).map fun test => "if (" ++ test ++ ") " ++ failure
  | .boolean => return if raw then [s!"if (*(const unsigned char *)&({x}) > 1) {failure}"] else []
  | .array n elem =>
    let i := s!"i{depth}"
    return elementChecks i (toString n) (← fieldChecks l p elem s!"{x}.data[{i}]" failure (depth+1) raw)
  | .named name args =>
    let r := (l.products[name]? <|> p.findRecord? name).get!
    if !r.vtable.isEmpty then return []
    let check := fun (fields : List (Field × Nat)) => do
      let mut rev := []
      for (f,i) in fields do
        if needsField raw (← get) f.ty then
          rev := (← fieldChecks l p f.ty s!"{x}.{l.field t i}" failure depth raw).reverseAux rev
      return rev.reverse
    if r.cases.isEmpty then
      let fields := r.fieldsAt args
      -- Raw object reads keep the field schedule used by the object proof.
      let packed := if !raw && r.reprC then packedRanges? l fields x failure depth else none
      let tests ← match packed with
        | some tests => pure tests
        | none => check fields.zipIdx
      if tests.isEmpty then modify (·.insert (t,raw))
      return tests
    let cases ← (r.casesAt args).zipIdx.filterMapM fun ((_,fields),ordinal) => do
      let tests ← check fields
      if tests.isEmpty then return none
      return some (s!"if ({x}.tag == {ordinal}) " ++ "{ " ++ String.intercalate " " tests ++ " }")
    return s!"if ({x}.tag >= {r.cases.length}) {failure}" :: cases
  | _ => return []

def checks (l : Layout) (p : Checked) (t : Ty) (x failure : String) : Checks (List String) := do
  if needsField true (← get) t then fieldChecks l p t x failure 0 true else pure []

def isView (ty : Ty) := ty matches .view .. | .slice _ | .ref _

def inputValue (s : Slot) (i : Nat) : String :=
  if s.hostEdit then s!"(*x{i})" else s!"x{i}"

def address? (s : Slot) : Option (Ty × Bool) :=
  match s.ty with
  | .ref elem => some (elem, false)
  | t => if s.hostEdit then some (t, true) else none

/-- The declaration pass validates the layouts. Reuse unrestricted products
    across inputs of the same adapter. -/
def inputChecks (l : Layout) (p : Checked) (s : Slot) (i : Nat)
    (failure : String) (raw : Bool) : Checks (List String) := do
  let check := fun (t : Ty) x => do
    if !(t matches .boolean) && needsField raw (← get) t then fieldChecks l p t x failure 0 raw else pure []
  match s.ty with
  | .slice e => return elementChecks "at" s!"n{i}" (← check e s!"p{i}[at]")
  | .ref e => check e s!"(*x{i})"
  | t => check t (inputValue s i)

private def aggregates (p : Checked) (l : Layout) (roots : List Ty) : Result (List Ty) := do
  if roots.isEmpty then return []
  let plain := HostABI.bufferVisibility p.records l l.types
  -- Disposer generation needs every resident layout. A public header
  -- describes only the elements a recipient may access through a span.
  let visible : Ty → Result (List Ty) := fun t => match t with
    | .buf e => .ok (if plain.get.val e then [e] else [])
    | .slots _ => .ok []
    | .ref e => if Foreign.privateObject p.findRecord? e then .ok [] else typeDependencies p t
    | .named n args => do
      let some r := l.products[n]? | typeDependencies p t
      if r.vtable.isEmpty then return ← recordDependencies p.records n args r
      -- A loan needs only a tag. A transfer names the owner's inline fields.
      let find := (RecordIndex.forMethods p.records r.vtable).val
      return r.vtable.flatMap fun (_,slots) => slots.filterMap fun slot =>
        if (Foreign.readerInput? find slot).isSome then none
        else if slot.2 == .edit && (Foreign.privateCarrier? find slot).isSome then none
        else methodLayout? slot
    | _ => typeDependencies p t
  return (← Analysis.Postorder.ofRoots roots visible).1.filter fun t => t matches .array .. | .named ..

/-- Host products and snapshot carriers use the same guarded C layouts. -/
def hostDeclarations (p : Checked) (l : Layout) (types : List Ty)
    (needsABI := !types.all l.isPublicObject) : Result (List Declaration) := do
  let l := {l with namePrefix := "vv_", separate := true}
  let mut out : Array Declaration := #[]
  if needsABI then out := out.push (.named "VIVE_ABI_H" HostABI.hostInclude)
  let sizes := l.objectSizes p types
  for t in types do
    if !(t matches .named .. | .array ..) then continue
    let decl ← objectDeclaration p l sizes t true
    out := out.push decl
    if let some {members := .table _ aliases,..} := decl.publicType? then
      for (name,target) in aliases do
        out := out.push (.typedef name target)
  return out.toList ++ aliases l types Declaration.typedef

def declarations (p : Checked) (l : Layout) (args : List (Slot × Nat))
    (byValue := false) (snapshots : List Ty := []) (owners := false) :
    Result (List Declaration × List String) := do
  let roots := Analysis.unique <| args.filterMap fun (s,_) => match s.ty with
    | .slice .bytes | .ref (.slots _) => none
    | .buf e | .ref (.buf e) | .view _ e | .slice e | .ref e => some e
    | .array .. | .named .. => some s.ty
    | _ => none
  if roots.isEmpty && snapshots.isEmpty then return ([],[])
  -- Public products and arrays get their checked geometry in objectDeclaration.
  for t in roots do
    unless l.isPublicObject t do ObjectShape.validate p.records t
  let direct ← aggregates p l roots
  -- Both dependency lists already precede their users.
  let types := if direct.isEmpty then snapshots else if snapshots.isEmpty then direct else
    let exposed := Std.HashSet.ofList direct
    direct ++ snapshots.filter (!exposed.contains ·)
  let cs ← hostDeclarations p l types (owners || !direct.all l.isPublicObject)
  let rs ← if byValue then (direct.filter l.isPublicObject).mapM (rustDeclaration p l) else pure []
  return (cs,rs)

def providerObjects (p : Checked) (l : Layout) (providers : List (String × Provider)) : Result (List String) := do
  let roots := providers.flatMap fun (_,provider) => provider.params.flatMap Foreign.Param.objectTypes
  let types ← aggregates p l roots
  return (← hostDeclarations p l types).map (·.text)

end Vive.Core.Native.Object
