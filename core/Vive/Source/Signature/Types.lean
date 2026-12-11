-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap
import Vive.Core.IR.FieldIdentity
import Vive.Core.IR.Interface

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

def InputGroups.ofPaths (paths : List (String × List String)) : InputGroups := Id.run do
  let mut g : InputGroups := {}
  for (name,path) in paths do
    let mut parent := ""
    for label in path.dropLast do
      parent := if parent.isEmpty then label else parent ++ "." ++ label
      g := {g with widths := g.widths.insert parent (g.widths.getD parent 0 + 1)}
    g := {g with
      paths := g.paths.insert name path
      members := g.members.insert (".".intercalate path) name}
  return g

/-- Call-site modes and ordered results that physical frame occupancy alone
    cannot express. Package headers carry the same declaration as source. -/
structure LogicalCall where
  inputPaths? : Option (List (String × List String)) := none
  consumed : List String := []
  success : List String := []
  failure : List String := []
  defaults? : Option (List (String × Int)) := none
  deriving Repr, Inhabited

def LogicalCall.inputGroups (s : LogicalCall) : InputGroups :=
  match s.inputPaths? with
  | none => {}
  | some paths => .ofPaths paths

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
  /-- Local method name in an explicitly bound provider namespace. -/
  providerMethod? : Option String := none
  deriving Repr, Inhabited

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

/-- A bare exit name inherits its formal's type. An explicit type describes
    the result of a flow-typed location. Omitted locations are vacant. -/
def Signature.exitFields (s : Signature) (e : Exit) : List String :=
  (e.tokens s.entry).map fun token =>
    if token.contains ':' || token.startsWith "@" || token.startsWith "%" then token
    else match s.formals.find? (·.name == token) with
      | some f => f.type.elim token (fun type => token ++ ":" ++ type)
      | none => token

def Signature.resultType (s : Signature) (name : String) : Option String :=
  (s.ok.fields ++ s.err.fields).findSome? fun token => match token.splitOn ":" with
    | [field, type] => if field == name && type != "vacant" then some type else none
    | _ => none

end Vive.Source
