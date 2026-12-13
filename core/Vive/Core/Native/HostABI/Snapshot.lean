-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.BorrowedValues
import Vive.Core.Native.HostABI.Interface
import Vive.Core.Native.HostABI.Adapters
import Vive.Core.IR.CaseFields

/-! A private aggregate lives inline in a typed host carrier. A
    copyable snapshot records readiness. A move-only owner records the
    package destructor, which also identifies the live concrete type. -/
namespace Vive.Core.Native.HostABI.Snapshot

private def aggregate? (s : Slot) : Option Ty := do
  let t := s.ty.referent
  guard (t matches .named .. | .array ..)
  return t

def type? (l : Layout) (s : Slot) := (aggregate? s).filter (!l.isPublicObject ·)

def hasValueInput (s : Slot) :=
  s.live && !s.hostEdit && (s.ty matches .named .. | .array ..)

def privateInput (l : Layout) (s : Slot) := hasValueInput s && !l.isPublicObject s.ty

def copies (d : Proc) (s : Slot) (i : Nat) :=
  hasValueInput s && (d.requiredReadOnly.contains i || d.valueInputs.contains s.name)

def take (l : Layout) (d : Proc) (s : Slot) (i : Nat) :=
  privateInput l s && !copies d s i

/-- Once the worker has admitted the transfer, only a physical return
    in the original slot can give its disposer back to the caller. -/
def restore (d : Proc) (s : Slot) (fault : Bool) : Option String :=
  match d.liveOnExit true s, d.liveOnExit false s with
  | true, true => some (if fault then "state_status >= 0" else "true")
  | true, false => some "ok"
  | false, true => some (if fault then "state_status == 0" else "!ok")
  | false, false => none

/-- Give each linked constructor and its readers the same drop function.
    Public objects and copyable snapshots have no such dependency. -/
def privateOwners (records : List Record) (types : List Ty) : List Ty :=
  types.eraseDups.filter fun t => Foreign.privateObject records t && !Foreign.admitsSnapshot records t

def ownerTypes (records : List Record) (d : Proc) : List Ty :=
  privateOwners records (d.args.filterMap aggregate?)

def parameter (t : Ty) (owned shared : Bool) (name : String) : Parameter :=
  if owned && shared then .reader (reader t) ("vv_ref_" ++ label t) name
  else
    let cv := if shared then "const " else ""
    .wrapped (cv ++ carrier t owned ++ " *") (cv ++ "vv_val_" ++ label t) name

def declarations (p : Checked) (l : Layout) (owned : Std.HashSet Ty) (roots : List Ty) : Result (List Object.Declaration) := do
  if roots.isEmpty then return []
  let l := {l with namePrefix := "vv_", separate := true}
  unless owned.isEmpty do
    let owners := roots.filter owned.contains
    for t in owners do
      unless Foreign.admitsOwner p.records t do throw (Foreign.ownerRefusal p.records t)
    if (← reachableTypes p owners).any Ty.isBorrowed then
      throw "persistent state cannot contain a call-scoped borrow"
  let layouts ← Object.hostDeclarations p l (← headerTypes p roots) (!owned.isEmpty)
  return layouts ++ carriers l roots owned.contains

/-- Vacated or faulted carriers have no readable payload, even through Rust. -/
private def rustSnapshot :=
  "#[repr(C)] pub struct Snapshot<T: Copy> { value: core::mem::MaybeUninit<T>, ready: u8 }
impl<T: Copy> Snapshot<T> {
    pub fn new(value: T) -> Self { Self { value: core::mem::MaybeUninit::new(value), ready: 1 } }
    pub fn get(&self) -> Option<&T> { (self.ready != 0).then(|| unsafe { self.value.assume_init_ref() }) }
}"

def objects (p : Checked) (l : Layout) (d : Proc) (owned : Std.HashSet Ty) (byValue : Bool) (roots : List Ty) (args : List (Slot × Nat)) :
    Result (List Object.Declaration × RustObjects) := do
  if roots.isEmpty then
    let (cs,rs) ← Object.declarations p l args
    return (cs,fun _ => rs)
  if byValue && !owned.isEmpty then throw "an owner uses the status ABI"
  for (s,i) in args do
    if let some t := type? l s then
      if hasValueInput s then
        if owned.contains t && copies d s i then
          throw s!"'{s.name}' needs a reference to its opaque value"
      else if s.live then
        unless d.liveOnExit true s && d.liveOnExit false s do
          throw s!"'{s.name}' must stay live on both exits"
      else if (s.ty matches .ref _) && !owned.contains t then
        throw s!"'{s.name}' needs a mobile owner for a projected reference"
      else if owned.contains t && !d.isFreshSuccessResult s then
        throw s!"'{s.name}' must produce its owner only on success"
  let (cs,rs) ← Object.declarations p l (args.filter fun (s,_) => (type? l s).isNone)
  if byValue then
    let inputs := args.filterMap fun (s,_) => if s.live then type? l s else none
    let (layouts,values) ← BorrowedABI.Values.prepare p l inputs roots
    let rust : RustObjects := fun label =>
      let v := values (label d.origin)
      let wrappers := roots.map fun t =>
        "#[allow(non_camel_case_types)] pub type " ++ carrier t false ++ " = Snapshot<" ++ v.outer t ++ ">;"
      rs ++ v.rust ++ (rustSnapshot :: wrappers)
    let handles := carriers {l with namePrefix := "vv_", separate := true} roots owned.contains
    return (cs ++ layouts ++ handles,rust)
  return (cs ++ (← declarations p l owned roots),fun _ => rs)

/-- At the C boundary, check only the active arm. Public products use
    their ordinary scalar checks. Inactive union members are unreadable. -/
partial def validate (l : Layout) (p : Checked) (t : Ty) (x refuse : String) (depth : Nat) : List String := Id.run do
  if t.isScalar then return Object.checks (.scalar t) x refuse depth true
  if let .array n elem := t then
    let i := s!"i{depth}"
    return Object.elementChecks i (toString n) (validate l p elem s!"{x}.data[{i}]" refuse (depth+1))
  let .named name args := t | return []
  let r := (p.records.find? (·.name == name)).get!
  let check := fun ((f,i) : Field × Nat) => validate l p f.ty s!"{x}.{l.field t i}" refuse depth
  if r.cases.isEmpty then return (r.fieldsAt args).zipIdx.flatMap check
  let cases := (r.casesAt args).zipIdx.filterMap fun ((_,fields),ordinal) =>
    let checks := fields.flatMap check
    if checks.isEmpty then none
    else some (s!"if ({x}.tag == {ordinal}) " ++ "{ " ++ String.intercalate " " checks ++ " }")
  return s!"if ({x}.tag >= {r.cases.length}) {refuse}" :: cases

def inputChecks (l : Layout) (p : Checked) (t : Ty) (i : Nat) (failure : String) : List String :=
  let refuse := "return " ++ failure ++ ";"
  s!"  if (!x{i}->ready) {refuse}" :: validate l p t s!"x{i}->value" refuse 0

/-- The inline header already imports a stable pointer. A linked entry
    provides its own static pointer for a field without a host carrier. -/
def readOutput (l : Layout) (t : Ty) (i : Nat) : List String :=
  let (domain, setup) := readerDomain l t s!"domain{i}"
  setup ++ [s!"  {reader t} x{i}; x{i}.domain = &{domain};"]

def localArg (l : Layout) (owned : Std.HashSet Ty) (d : Proc) (s : Slot) (i : Nat) : List String :=
  match type? l s with
  | none => if s.live then [] else [s!"  {l.ctype s.ty} x{i};"]
  | some t =>
    let owns := owned.contains t
    if s.ty matches .ref _ then
      if s.live then
        let value := if owns then s!"x{i}.value" else s!"&x{i}->value"
        [s!"  {l.ctype s.ty} r{i} = {value};"]
      else readOutput l t i
    else if !s.live then
      let live := if owns then "drop = " ++ l.dropName t else "ready = 1"
      [s!"  {carrier t owns} x{i}; x{i}.{live};"]
    else if copies d s i then [s!"  {l.ctype t} r{i} = x{i}->value;"]
    else []

def argument (d : Proc) (i : Nat) (s : Slot) (byValue : Bool) : String :=
  if !s.live then s!"&x{i}.value"
  else if (s.ty matches .ref _) || copies d s i then (if byValue then "" else "&") ++ s!"r{i}"
  else s!"&x{i}->value"

end Vive.Core.Native.HostABI.Snapshot
