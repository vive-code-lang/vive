-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap
import Vive.Analysis.Membership
import Vive.Core.IR.FieldIdentity
import Vive.Core.IR.Interface
import Vive.Source.Delimited

/-! Frame data shared by the frontends, checked calls and authoring queries. -/
namespace Vive.Source

/-- A place is passed in its declared state. A read requests checked
    readonly access. An edit binds the caller's place for updates.
    A value requests an independent copy. -/
inductive SlotMode where
  | place | read | value | edit
  deriving DecidableEq, Repr, Inhabited

/-- A formal binds one location for the duration of a call. A type on a vacant
    location constrains the value the procedure may produce there. A bare
    location acquires its kind from the operations and its declared exits. -/
structure Formal where
  name : String
  type : Option String
  live : Bool
  mode : SlotMode := .place
  brand : Option Core.IR.FieldIdentity := none
  deriving Repr, Inhabited

def Formal.byValue (f : Formal) := f.mode == .value

inductive Field where
  | slot (formal : Formal)
  | capability (marker : String)
  | group (marker : String)
  deriving Repr, Inhabited

structure Exit where
  inheritEntry : Bool
  fields : List String
  deriving DecidableEq, Repr, Inhabited

/-- Names of independent formal inputs reached through qualified signature
    splices. No group has a physical place of its own. -/
structure InputGroups where
  members : Std.HashMap String String := {}
  paths : Std.HashMap String (List String) := {}
  widths : Std.HashMap String Nat := {}
  deriving Repr, Inhabited

def InputGroups.ofPaths (paths : List (String × List String)) : InputGroups :=
  -- Unpack the maps to keep updates in place.
  paths.foldl (init := {}) fun ⟨members,byName,widths⟩ (name,path) =>
    let (widths,key) := path.tail.foldl (init := (widths,path.headD "")) fun (widths,key) label =>
      (widths.insert key (widths.getD key 0 + 1),key ++ "." ++ label)
    {widths, paths := byName.insert name path, members := members.insert key name}

/-- Ordered transfers and their shared membership test. -/
structure Transfers where
  names : List String
  contains : String → Bool
  contains_eq : contains = names.contains

attribute [simp] Transfers.contains_eq

instance : DecidableEq Transfers := fun ⟨a,p,h⟩ ⟨b,q,i⟩ =>
  decidable_of_iff (a = b) ⟨by rintro rfl; cases h; cases i; rfl, congrArg Transfers.names⟩

def Transfers.ofList (names : List String) : Transfers :=
  ⟨names, Analysis.withMembers names.length names id, rfl⟩

instance : Inhabited Transfers := ⟨.ofList []⟩
instance : Repr Transfers := ⟨fun t => reprPrec t.names⟩

/-- Call-site modes and ordered results that physical frame occupancy alone
    cannot express. Package headers carry the same declaration as source. -/
structure LogicalCall where
  inputPaths? : Option (List (String × List String)) := none
  consumed : Transfers := default
  success : List String := []
  failure : List String := []
  defaults? : Option (List (String × Int)) := none
  deriving Repr, Inhabited

def LogicalCall.inputGroups (s : LogicalCall) : InputGroups :=
  match s.inputPaths? with
  | none => {}
  | some paths => .ofPaths paths

/-- A group keeps its public path. Its root can need backticks as an
    instruction operand. The field names after the root are contextual. -/
@[inline] def inputNames (target : Option LogicalCall) (root : String → String) : Std.HashMap String String :=
  ((target.bind (·.inputPaths?)).getD []).foldl (fun names (slot,path) =>
    names.insert slot (".".intercalate (path.modifyHead root))) {}

def inputLabels (target : Option LogicalCall) := inputNames target id

structure Signature where
  entry : List Field
  ok : Exit
  err : Exit
  logical : Option LogicalCall := none
  /-- An interface method carries its relative name and ordered sibling names.
      Associated types follow the receiver in the declaration's type parameters. -/
  member : Option Core.IR.InterfaceMember := none
  /-- Shared result loans default to this receiver for both a method
      and the indirect provider generated from its declaration. -/
  openReceiver? : Option String := none
  /-- An omitted spawn bound permits inference only in a private declaration. -/
  spawn? : Option Bool := none
  deriving Repr, Inhabited

def spawnPermission (isPrivate : Bool) (bound : Option Bool) :=
  if isPrivate then bound else some (bound.getD false)

def Signature.formals (s : Signature) := s.entry.filterMap fun
  | .slot f => some f
  | _ => none

/-- Number the requests in the current storage layout. Expanding a group
    or inserting a captured place preserves each original slot's mode. -/
def Signature.requiredReadOnly (s : Signature) : List Nat :=
  s.formals.zipIdx.filterMap fun (f,i) => if f.mode == .read then some i else none

def Field.entryToken : Field → String
  | .slot f => if f.live then f.name ++ ":" ++ f.type.getD "word" else f.name
  | .capability token | .group token => token

def Exit.tokens (e : Exit) (entry : List Field) : List String :=
  (if e.inheritEntry then entry.filterMap fun
    | .slot f => if f.live then some (Field.slot f).entryToken else none
    | f => some f.entryToken
   else []) ++ e.fields

@[inline] def Exit.annotation (token : String) : Option (String × String) := do
  let (name,some ty) ← slotField? token | none
  if ty == "vacant" then none else some (name,ty)

def Signature.resultType (s : Signature) (name : String) : Option String :=
  (s.ok.fields ++ s.err.fields).findSome? fun token =>
    (Exit.annotation token).bind fun (key,ty) => if name == key then some ty else none

end Vive.Source
