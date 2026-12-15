-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.FrameSyntax
import Vive.Source.Syntax
import Vive.Source.FrameMarkers

/-! Expand named storage into the formal slots of a physical
    procedure. Hidden names are internal to the binding pass.
    The same binding identifies entry members, exit members and cuts. -/
namespace Vive.Frontend.Layouts
open Source (Procedure Signature Field Formal Exit)
open FrameSyntax (Frame)

/-- Parentheses split Core operands. An unescaped internal backtick
    keeps Surface quotations from spelling the binding. -/
def hiddenName (frame name : String) := s!"(private `{frame} {name}`)"

/-- Recognize an internal lender in both spaced and compact operands. -/
def hiddenOperand (name : String) := name.startsWith "(private" && name.endsWith "`)"

/-- Public reports show the declared member label. Checking uses the complete identity. -/
def memberLabel (name : String) :=
  if hiddenOperand name then ((name.dropRight 2).toSubstring.takeRightWhile (· != ' ')).toString else name

/-- A bound import has private slots for its unexposed members.
    Other cuts supply ordinary places for brand checking. -/
@[inline] def physical (file? : Option String) (frame : Frame) : Analysis.NameIndex String :=
  if file?.any (frame.origin != ·) then
    Analysis.withMembers frame.exposed.length frame.exposed fun exposed =>
      ⟨fun name => if exposed name then name else hiddenName frame.key name⟩
  else ⟨id⟩

/-- Prepare the state and exposure lookups once per field walk. -/
abbrev withSlots (file? : Option String) (u : FrameSyntax.Use)
    (read : (String → String) → (SourceSlots.Field → Bool) → α) :=
  let names := u.selected.getD []
  Analysis.withMembers names.length names fun selected =>
    read (physical file? u.frame).get (u.active · selected)

def inputGroup (file? : Option String) (u : FrameSyntax.Use) :=
  withSlots file? u fun name live =>
    u.frame.fields.mapIdx fun i field => Field.slot
      {name := name field.name, type := field.type, live := live field, brand := some ⟨u.frame.name,i,u.frame.origin⟩}

def entryField (frames : FrameSyntax.Index) (file? : Option String) : Field → Except String (Option Frame × List Field)
  | .group tok => do
    if Source.hasMarker tok '%' then
      let u ← FrameSyntax.resolve frames tok
      return (some u.frame,inputGroup file? u)
    if tok == "-" || Source.hasMarker tok '@' then return (none,[])
    throw "missing layout field"
  | other => .ok (none,[other])

/-- Each input group contributes all its slots, even in an empty state. -/
structure Layout where
  origin : String
  frames : List Frame
  entry : List Field

/-- The entry already supplies each active member's type. -/
def resultGroup (file? : Option String) (u : FrameSyntax.Use) :=
  withSlots file? u fun name live =>
    u.frame.fields.filterMap fun field => if live field then some (name field.name) else none

/-- Scan directly for a single result. Repeated lookups share projected names. -/
@[specialize] def resultNames (width : Nat) (xs : List α) (name? : α → Option String) :
    Thunk (Analysis.NameIndex Bool) :=
  if width == 1 then .pure ⟨fun n => Id.run <| xs.anyM fun x => pure ((name? x).any (· == n))⟩
  else .mk fun _ => Analysis.withMembers width (xs.filterMap name?) .mk

/-- Only imported frames can hide a name. A visible slot may share it. -/
def Layout.openNames (caller : Layout) (width : Nat) : Thunk (Analysis.NameIndex Bool) :=
  if caller.frames.all (·.origin == caller.origin) then .pure ⟨fun _ => true⟩
  else resultNames width caller.entry fun | .slot f => some f.name | _ => none

/-- Both exits share these lookups. Pass them to the reader as values
    so that each forced index is built once. -/
def exitPart (frames : FrameSyntax.Index) (caller : Layout) (width : Nat) :
    Analysis.NameIndex (Except String (List String)) :=
  let bound := resultNames width caller.frames fun f => some f.key
  ⟨read bound (caller.openNames width)⟩
where
  read (bound visible : Thunk (Analysis.NameIndex Bool)) (w : String) : Except String (List String) := do
    if Source.hasMarker w '%' then
      let u ← FrameSyntax.resolve frames w
      unless bound.get.get u.frame.key do throw s!"frame mismatch in result '{w}'"
      return resultGroup (some caller.origin) u
    let name := Text.before w ':'
    unless visible.get.get name do
      if let some f := caller.frames.find? fun f => f.hides caller.origin name && f.fields.any (·.name == name) then
        throw s!"private field '{name}' of frame {f.name}"
    return [w]

def result (parts : Analysis.NameIndex (Except String (List String))) (e : Exit) : Except String Exit := do
  return {e with fields := ← e.fields.flatMapM parts.get}

def frameKeys (entry : List Field) (key : String → Option String) :=
  entry.filterMap fun | .group token => key token | _ => none

abbrev grouped := Signature.hasGroups

def groups (frames : FrameSyntax.Index) (origin : String) (p : Procedure) : Except String (Procedure × Option String) := do
  unless grouped p.frame do return (p,none)
  let parts ← p.frame.entry.mapM (entryField frames (some origin))
  let entry := parts.flatMap Prod.snd
  let layout : Layout := ⟨origin,parts.filterMap Prod.fst,entry⟩
  let exits := exitPart frames layout (p.frame.ok.fields.length + p.frame.err.fields.length)
  let ok ← result exits p.frame.ok
  let err ← (if p.frame.ok = p.frame.err then pure ok else result exits p.frame.err)
  return ({p with frame := {p.frame with entry,ok,err}},some origin)

end Vive.Frontend.Layouts
