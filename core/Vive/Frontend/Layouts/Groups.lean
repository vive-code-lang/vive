-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.FrameSyntax
import Vive.Source.Syntax

/-! Expand named storage into the formal slots of a physical
    procedure. Hidden names are internal to the binding pass.
    The same binding identifies entry members, exit members and cuts. -/
namespace Vive.Frontend.Layouts
open Source (Procedure Signature Field Formal Exit)
open FrameSyntax (Frame)

/-- Parentheses split Core operands. An unescaped internal backtick
    keeps Surface quotations from spelling the binding. -/
def hiddenName (frame name : String) := s!"(private `{frame} {name}`)"

/-- Imported members belong to their frame. An ungrouped caller
    supplies ordinary places, subject to the checked brand at the cut. -/
def physical (file? : Option String) (frame : Frame) (name : String) :=
  if file?.any (frame.hides · name) then hiddenName frame.name name else name

def member (file? : Option String) (u : FrameSyntax.Use) (field : SourceSlots.Field) (i : Nat) : Formal :=
  {name := physical file? u.frame field.name, type := field.type
   live := u.active field, brand := some ⟨u.frame.name,i,u.frame.origin⟩}

def entryField (frames : List Frame) (file? : Option String) : Field → Except String (List Field)
  | .group tok => do
    if "%".isPrefixOf tok then
      let u ← FrameSyntax.resolve frames tok
      return u.frame.fields.zipIdx.map fun (field,i) => .slot (member file? u field i)
    if tok == "-" || "@".isPrefixOf tok then return []
    throw "missing layout field"
  | other => .ok [other]

/-- The entry already supplies each active member's type. -/
def resultGroup (file? : Option String) (u : FrameSyntax.Use) :=
  (u.frame.fields.filter u.active).map fun f => physical file? u.frame f.name

def result (frames : List Frame) (caller : FrameCalls.Proc) (e : Exit) : Except String Exit := do
  return {e with fields := ← FrameSyntax.exitTokens frames caller e.fields (resultGroup (some caller.origin))}

def grouped (s : Signature) :=
  s.entry.any (· matches .group _) || (s.ok.fields.any ("%".isPrefixOf ·) || s.err.fields.any ("%".isPrefixOf ·))

def groups (frames : List Frame) (origin : String) (p : Procedure) : Except String (Procedure × Option String) := do
  unless grouped p.frame do return (p,none)
  let layout ← FrameSyntax.entry frames (p.frame.entry.map (·.entryToken))
  let symbol : FrameCalls.Proc := ⟨p.name,origin,false,layout⟩
  let entry ← p.frame.entry.flatMapM (entryField frames (some origin))
  let ok ← result frames symbol p.frame.ok
  let err ← result frames symbol p.frame.err
  return ({p with frame := {p.frame with entry,ok,err}},some origin)

end Vive.Frontend.Layouts
