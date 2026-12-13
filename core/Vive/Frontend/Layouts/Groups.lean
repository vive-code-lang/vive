-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.FrameSyntax
import Vive.Source.Syntax

/-! Expand named storage into the formal slots of a physical
    procedure. Hidden names are internal to the binding pass.
    The same binding identifies entry members, exit members and cuts. -/
namespace Vive.Frontend.Layouts
open Source (Procedure Signature Field Formal Exit)
open FrameSyntax (Frame)

abbrev MemberNames := List (String × String)

def MemberNames.physical (names : MemberNames) (name : String) := (names.lookup name).getD name

def hiddenName (name : String) := s!"(private field {name})"

def groupNames (frames : List Frame) (caller : FrameCalls.Proc) : MemberNames :=
  caller.slots.map fun f =>
    (f.name,if (FrameSyntax.visible frames caller f).isEmpty then hiddenName f.name else f.name)

def active (u : FrameSyntax.Use) (f : SourceSlots.Field) :=
  u.live.contains f.name && f.kind != .vacant

def memberType : System.Kind → Option String
  | .word => some "word" | .owner => some "owner" | .vacant => none

def member (names : MemberNames) (u : FrameSyntax.Use) (field : SourceSlots.Field) (i : Nat) : Formal :=
  {name := names.physical field.name, type := memberType field.kind
   live := active u field, brand := some ⟨u.frame.name,i,u.frame.origin⟩}

def entryField (frames : List Frame) (names : MemberNames) : Field → Except String (List Field)
  | .group tok => do
    if "%".isPrefixOf tok then
      let u ← FrameSyntax.resolve frames tok
      return u.frame.fields.zipIdx.map fun (field,i) => .slot (member names u field i)
    if tok == "-" || "@".isPrefixOf tok then return []
    throw "missing layout field"
  | other => .ok [other]

def resultGroup (names : MemberNames) (u : FrameSyntax.Use) :=
  (u.frame.fields.filter (active u)).map fun f =>
    ({f with name := names.physical f.name} : SourceSlots.Field).token

def resultField (frames : List Frame) (caller : FrameCalls.Proc) (names : MemberNames) (tok : String) :=
  FrameSyntax.exitPart frames caller tok (resultGroup names)

def result (frames : List Frame) (caller : FrameCalls.Proc) (names : MemberNames) (e : Exit) : Except String Exit := do
  return {e with fields := ←e.fields.flatMapM (resultField frames caller names)}

def grouped (s : Signature) :=
  s.entry.any (· matches .group _) || (s.ok.fields.any ("%".isPrefixOf ·) || s.err.fields.any ("%".isPrefixOf ·))

def groups (frames : List Frame) (origin : String) (p : Procedure) : Except String (Procedure × MemberNames) := do
  unless grouped p.frame do return (p,[])
  let layout ← FrameSyntax.entry frames (p.frame.entry.map (·.entryToken))
  let symbol : FrameCalls.Proc := ⟨p.name,origin,false,layout⟩
  let names := groupNames frames symbol
  let entry ← p.frame.entry.flatMapM (entryField frames names)
  return ({p with frame := {p.frame with entry,
                                         ok := ←result frames symbol names p.frame.ok,
                                         err := ←result frames symbol names p.frame.err}},names)

end Vive.Frontend.Layouts
