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

def hiddenName (name : String) := s!"(private field {name})"

def groupNames (frames : List Frame) (caller : FrameCalls.Proc) : MemberNames :=
  let fields := caller.slots.zip (FrameSyntax.visible frames caller)
  fields.map fun (f,visible) => (f.name,if visible.isEmpty then hiddenName f.name else f.name)

def renameField (names : MemberNames) (token : String) :=
  match token.splitOn ":" with
  | n :: rest => String.intercalate ":" ((names.lookup n |>.getD n) :: rest)
  | [] => token

def memberType : System.Kind → Option String
  | .word => some "word" | .owner => some "owner" | .vacant => none

def member (frames : List Frame) (names : MemberNames) (slot : FrameCalls.Slot) (state : String) :
    Except String Field := do
  let some (name,i) := slot.brand | throw "missing layout field"
  let some f := frames.find? (·.name == name) | throw s!"unknown frame '{name}'"
  let some field := f.fields[i]? | throw "missing layout member"
  return .slot {
    name := (names.lookup field.name).getD field.name, type := memberType field.kind
    live := state.contains ':', brand := some ⟨name,i,f.origin⟩ }

def entryField (frames : List Frame) (names : MemberNames) : Field → Except String (List Field)
  | .group tok => do
    let members ← FrameSyntax.entryPart frames tok
    (members.slots.zip members.tokens).mapM fun (field,state) => member frames names field state
  | other => .ok [other]

def resultField (frames : List Frame) (caller : FrameCalls.Proc) (names : MemberNames) (tok : String) :
    Except String (List String) := do
  let words ← FrameSyntax.exitPart frames caller tok
  let live := if tok.startsWith "%" then words.filter (·.contains ':') else words
  return live.map (renameField names)

def result (frames : List Frame) (caller : FrameCalls.Proc) (names : MemberNames) (e : Exit) : Except String Exit := do
  return {e with fields := ←e.fields.flatMapM (resultField frames caller names)}

def readOnly (s : Signature) (expanded : List Formal) : List Nat :=
  s.requiredReadOnly.map fun i =>
    match s.formals[i]? with
    | none => expanded.length
    | some old => (expanded.findIdx? (fun f : Formal => f.name == old.name)).getD expanded.length

def grouped (s : Signature) :=
  s.entry.any (· matches .group _) || (s.ok.fields.any (·.startsWith "%") || s.err.fields.any (·.startsWith "%"))

def groups (frames : List Frame) (origin : String) (p : Procedure) : Except String (Procedure × MemberNames) := do
  unless grouped p.frame do return (p,[])
  let layout ← FrameSyntax.entry frames (p.frame.entry.map (·.entryToken))
  let symbol : FrameCalls.Proc := ⟨p.name,origin,false,layout.slots⟩
  let names := groupNames frames symbol
  let entry ← p.frame.entry.flatMapM (entryField frames names)
  let requiredReadOnly := readOnly p.frame {p.frame with entry}.formals
  return ({p with frame := {p.frame with entry,requiredReadOnly,
                                         ok := ←result frames symbol names p.frame.ok,
                                         err := ←result frames symbol names p.frame.err}},names)

end Vive.Frontend.Layouts
