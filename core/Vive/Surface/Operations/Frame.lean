-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Operations.Syntax
import Lean.Data.Json

namespace Vive.Surface.Operations
open Lean

structure Role where
  name : String
  coreType : String
  anchor : Option String
  entry : Bool
  ok : Bool
  err : Bool
  deriving Repr, Inhabited

structure Signature where
  target : String
  root : String
  roles : Array Role
  deriving Repr, Inhabited

/-- The resolver has already checked the selected public Core operation, its closed
    representation, both ordinary exits, and the identity of its retained root. -/
abbrev Resolve := String → Except String Signature

def Role.live (r : Role) (success : Bool) := if success then r.ok else r.err

def Signature.contract (s : Signature) : Json := Json.mkObj [
  ("roles",toJson <| s.roles.map fun r => Json.mkObj [("name",toJson r.name),("core_type",toJson r.coreType),
      ("anchor",toJson r.anchor),("entry",toJson r.entry),("ok",toJson r.ok),("err",toJson r.err)]),
  ("ordinary_exits",Json.mkObj [("ok",toJson ((s.roles.filter (·.ok)).map (·.name))),
                               ("err",toJson ((s.roles.filter (·.err)).map (·.name)))])]

structure Slot where
  name : String
  coreType : String
  anchor : Option String := none
  deriving Inhabited, Repr

structure Frame where
  slots : Array Slot := #[]
  indices : Std.HashMap String Nat := {}
  deriving Inhabited

def Frame.add (frame : Frame) (slot : Slot) : Frame :=
  ⟨frame.slots.push slot,frame.indices.insert slot.name frame.slots.size⟩

def Frame.slot? (frame : Frame) (name : String) : Option Slot := do
  frame.slots[← frame.indices[name]?]?

def Frame.id (frame : Frame) (name : String) := "a" ++ toString (frame.indices.get! name)

abbrev Live := Std.HashSet String

def Live.same (a b : Live) := a.size == b.size && a.all (fun item => b.contains item)
def Live.sorted (a : Live) := a.toList.mergeSort

structure OutputLine where
  text : String
  origin : Token
  deriving Repr, Inhabited

structure Unit where
  name : Token
  source : String
  frame : Signature
  lines : Array OutputLine
  metadata : Json
  locations : Option Json := none
  /-- Retained before materializing the labelled Core commands. -/
  authored : Syntax
  signatures : Resolve
  deriving Inhabited

def Unit.emit (u : Unit) (importPath : String) : String × Array Json :=
  let rows := u.lines.mapIdx fun i l =>
    Json.mkObj ([("core_line",toJson (i+3)),("line",toJson l.origin.line),("column",toJson l.origin.column)] ++
      (if u.source.isEmpty then [] else [("source",toJson u.source)]))
  ("import " ++ importPath ++ "\n\n" ++ String.intercalate "\n" (u.lines.map (·.text)).toList ++ "\n",rows)

structure Units where
  profile : String
  members : Array Unit
  deriving Inhabited

def Units.member (u : Units) (name : String) : Except String Unit :=
  match u.members.find? (·.name.text == name) with
  | some body => pure body
  | none => failAt (u.members[0]?.map (·.source) |>.getD "") (Site.atPosition 1 1) "S_OPERATION" s!"no private operation unit {name}"

def Units.emit (u : Units) (name importPath : String) : Except String (String × Array Json) := do
  return (← u.member name).emit importPath

def Units.contract (u : Units) (name : String) : Except String Json := do
  let body ← u.member name
  return body.frame.contract.mergeObj body.metadata

end Vive.Surface.Operations
