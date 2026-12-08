-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.SourceSlots
import Vive.Core.IR.FieldIdentity
import Vive.Core.IR.Interface

namespace Vive.Source

/-- A formal binds one location for the duration of a call. A type on a vacant
    location constrains the value the procedure may produce there. A bare
    location acquires its kind from the operations and its declared exits. -/
structure Formal where
  name : String
  type : Option String
  live : Bool
  byValue : Bool := false
  brand : Option Core.IR.FieldIdentity := none
  deriving Repr, Inhabited

inductive Field where
  | slot (formal : Formal)
  | capability (marker : String)
  | group (marker : String)
  deriving Repr, Inhabited

structure Exit where
  inheritEntry : Bool
  fields : List String
  deriving Repr, Inhabited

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
  edits : List String := []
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
  /-- Ordinary logical inputs. This is a checked obligation, not readonly evidence. -/
  requiredReadOnly : List Nat := []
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

private abbrev Result := Except String

def splitClause (marker : String) (words : List String) : Result (List String × List String) := do
  let (before, after) := words.span (· != marker)
  let _ :: rest := after | throw s!"expected '{marker}'"
  return (before, rest)

namespace Signature

def items : List String → Result (List String)
  | ["-"] => pure []
  | [] => throw "expected slot names or '-'"
  | words => pure words

def field (token : String) (byValue : Bool) : Result Field := do
  if !byValue && token.startsWith "@" then return .capability token
  if !byValue && token.startsWith "%" then return .group token
  match token.splitOn ":" with
  | [name] => return .slot ⟨← SourceSlots.identifier name, none, false, byValue, none⟩
  | [raw, type] =>
    let (name, vacant) ← SourceSlots.storageSlotName raw
    if type.isEmpty then throw s!"expected a type in '{token}'"
    if type == "vacant" then return .slot ⟨name, none, false, byValue, none⟩
    return .slot ⟨name, some type, !vacant, byValue, none⟩
  | _ => throw s!"expected name:type, got '{token}'"

def fields : List String → Result (List Field)
  | [] => pure []
  | ["val"] | "val" :: "val" :: _ => throw "expected a word parameter after 'val'"
  | "val" :: token :: rest => return (← field token true) :: (← fields rest)
  | token :: rest => return (← field token false) :: (← fields rest)

def exit : List String → Result Exit
  | "=" :: more => pure ⟨true, more⟩
  | words => return ⟨false, ← items words⟩

def parse (words : List String) : Result Signature := do
  let "in" :: rest := words | throw "expected 'in <slots> ok <slots> err <slots>'"
  let (args, rest) ← splitClause "ok" rest
  let (yes, no) ← splitClause "err" rest
  return {entry := ← fields (← items args), ok := ← exit yes, err := ← exit no}

end Signature

def Signature.formals (s : Signature) := s.entry.filterMap fun
  | .slot f => some f
  | _ => none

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
