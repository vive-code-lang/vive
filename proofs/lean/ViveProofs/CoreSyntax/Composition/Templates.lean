-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Template.Origin
import ViveProofs.CoreSyntax.Composition.Assembly
import Vive.Source.AssemblyText

/-! The fragment and static headers use the Surface grammar. Their
    indented payloads contain assembly members and physical frame
    fields, tables or maps together with logical declarations. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Closed Rules Sentence)
open Ebnf (Accepts)
open Vive.Surface.Frame.Collection (bodyMarker)

def FrameRows (cg : Rules) (n : String) (fs : List String) (xs : List String) :=
  Accepts cg (.ref "frame") (Ebnf.FrameRules.text n fs (xs.map (words false)))

def FrameBlock (cg : Rules) : List String → Prop
  | [] => False
  | hd::xs => match words false hd with
    | "frame"::n::fs => Ended false xs (FrameRows cg n fs)
    | _ => False

instance : Decidable (FrameBlock cg xs) := by
  unfold FrameBlock
  split
  · infer_instance
  · split
    · apply ended; exact fun _ => inferInstanceAs (Decidable (Accepts _ _ _))
    · infer_instance

def Static (sg cg : Rules) (path hd : String) (xs : List String) :=
  (Sentence sg "static-header" path hd .mixed ∧ Indented (active false xs) ∧ FrameBlock cg (active false xs)) ∨
    Template.Static sg cg path hd xs

def static_ (c : Closed sg) (cg : Rules) (path hd xs) : Decidable (Static sg cg path hd xs) :=
  letI := sentence c "static-header" path hd .mixed
  letI := Template.static_ c cg path hd xs
  inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ _))

namespace Staged

/-- An instruction block contributes physical members while its header
    opens the indentation level occupied by those members. The original
    text supplies the spelling of selectors and the depth of each row. -/
inductive Command
  | instructions (clause : String)
  | loop (source : String)
  | predicate (value : String)
  | alternative
  | local_ (source : String)
  | call (source : String)
  | member (source : String)

def command (raw physical : String) : Command :=
  let directive := Vive.Surface.Frame.FamilyDirective.control? raw.toSubstring.trimLeft
  let text := if directive.isSome || Vive.Surface.Frame.FamilyDirective.invokes raw.toSubstring
              then raw.trimLeft else physical.trimLeft
  if Vive.Source.AssemblyText.header raw.toSubstring then .instructions text
  else match words true text with
    | "static"::"for"::_ => .loop text
    | "static"::"if"::_ => .predicate (((text.drop "static".length).trimLeft.drop "if".length).trimLeft)
    | ["static","else"] => .alternative
    | "static"::"let"::_ => .local_ text
    | "expand"::_ => .call text
    | _ => if directive == some "let" || bodyMarker text then .local_ text else .member text

def Syntax (sg cg : Rules) (path : String) : Command → Prop
  | .instructions s => s = "" ∨ ((words true s).head? = some "clobber" ∧ Member cg s)
  | .alternative => True
  | .loop s => Sentence sg "static-header" path s .mixed
  | .predicate s => Sentence sg "logical-value" path s .mixed
  | .local_ s => Sentence sg (if bodyMarker s then "logical-line" else "family-declaration") path s .logical
  | .call s => Sentence sg "fragment-call" path s .mixed
  | .member s => Member cg s ∨ Target cg s

def syntax_ (c : Closed sg) (cg : Rules) (path : String) (k : Command) : Decidable (Syntax sg cg path k) := by
  cases k <;> unfold Syntax
  · infer_instance
  · exact sentence c _ _ _ _
  · exact sentence c _ _ _ _
  · infer_instance
  · exact sentence c _ _ _ _
  · exact sentence c _ _ _ _
  · infer_instance

def commands (source normalized : List String) :=
  (source.zip normalized).filterMap fun (raw,text) =>
    if (words true raw).isEmpty then none
    else some (raw.length - raw.trimLeft.length,command raw text)

def opens (k : Command) (depth : Nat) (tail : List (Nat × Command)) :=
  match k with
  | .instructions _ | .predicate _ | .alternative | .loop _ => true
  | .call _ => tail.head?.any (fun (x : Nat × Command) => decide (x.1 > depth))
  | _ => false

/-- A selector requires a deeper block. An outdent resumes at the exact
    width of a surrounding level. Each level keeps whether its most
    recent command was a predicate, the only possible partner of an else. -/
def nested (stack : List (Nat × Bool)) (opening : Bool) : List (Nat × Command) → Bool
  | [] => !opening
  | (n,k)::rest =>
    let current := (n,k matches .predicate _)
    let other := k matches .alternative
    if opening then
      n > stack.head!.1 && !other && nested (current::stack) (opens k n rest) rest
    else
      match stack.dropWhile (·.1 > n) with
      | (depth,predicate)::parents =>
        n != 0 && n == depth && (!other || predicate) && nested (current::parents) (opens k n rest) rest
      | [] => false

def Payload (sg cg : Rules) (path : String) (src lines : List String) :=
  let parts := commands src lines
  src.length = lines.length ∧ nested [(0,false)] true parts ∧ ∀ p ∈ parts, Syntax sg cg path p.2

def payload (c : Closed sg) (cg : Rules) (path src lines) : Decidable (Payload sg cg path src lines) := by
  letI : DecidablePred (fun p : Nat × Command => Syntax sg cg path p.2) := fun p => syntax_ c cg path p.2
  unfold Payload
  infer_instance

end Staged

structure InstructionRows where
  rows : List String
  selections : List (List String × List String) := []

def InstructionRows.Valid (rows : InstructionRows) (sg cg : Rules) (path : String) :=
  ∀ p ∈ rows.selections, Staged.Payload sg cg path p.1 p.2

def InstructionRows.valid (rows : InstructionRows) (c : Closed sg) (cg : Rules) (path : String) :
    Decidable (rows.Valid sg cg path) :=
  letI : DecidablePred (fun p : List String × List String => Staged.Payload sg cg path p.1 p.2) :=
    fun p => Staged.payload c cg path p.1 p.2
  inferInstanceAs (Decidable (∀ p ∈ rows.selections, Staged.Payload sg cg path p.1 p.2))

private def layoutRow (s : String) :=
  ["target","operand","clobber","instructions"].contains ((words true s).headD "")

/-- Use the block reader for the literal spelling of a physical member.
    An empty opener remains visible so the member grammar rejects it. -/
def assemblyRows (rows : List String) (supplied := false) : InstructionRows := Id.run do
  let call (s : String) := supplied && Vive.Surface.Frame.FamilyDirective.invokes s.toSubstring
  let opens (s : String) := Vive.Source.AssemblyText.header s.toSubstring || call s
  unless rows.any opens do return {rows}
  let text := String.intercalate "\n" rows
  let mut out := rows.toArray
  let mut selections := []
  for r in Vive.Source.Rows.all text do
    let head := out[r.number-1]!
    unless opens head do continue
    let .ok roles := Vive.Source.AssemblyText.prepare r.slice | continue
    let (stop,body) := Vive.Source.AssemblyText.read roles text (Vive.Source.AssemblyText.width r.slice) none r.after #[]
    if body.isEmpty then continue
    let payload := out.extract r.number stop.number
    -- An indented body supplied to expand can inherit instructions
    -- from the fragment. Keep the call and check every nested selector.
    let inherited := call head
    if inherited && payload.any layoutRow then continue
    let staged := payload.any (fun s => Vive.Surface.Frame.FamilyDirective.control s.toSubstring.trimLeft)
    unless inherited do
      let clause := if roles.clobbers.isEmpty then "" else
        (head.takeWhile Char.isWhitespace) ++ "clobber " ++ String.intercalate " " roles.clobbers.toList
      out := out.set! (r.number-1) clause
    for line in body do
      let raw := out[line.number-1]!
      -- An inner selector can bind marked operands. Check their concrete
      -- substitutions on the prepared stream after selection.
      if raw.trimLeft.front != '|' || (staged && raw.trimLeft.startsWith "|>") then
        let pad := raw.take (raw.length - raw.trimLeft.length)
        out := out.set! (line.number-1) (pad ++ "| " ++ line.words[1]!)
    if staged || inherited then
      selections := (payload.toList,(out.extract r.number stop.number).toList) :: selections
  return ⟨out.toList,selections⟩

/-- A fragment of literal instructions inherits the block and register
    roles of its caller. Only its original rows may use this reading.
    A fragment declaring its own assembly layout keeps that layout. -/
def fragmentRows (hd : String) (src normalized : List String) : List String :=
  if (words false hd).take 2 == ["asm","fragment"] && !src.any layoutRow then
    (assemblyRows ("instructions" :: src)).rows.tail
  else normalized

def Fragment (sg cg : Rules) (path hd : String) (src xs : List String) :=
  Sentence sg "fragment-header" path hd .mixed ∧ (src.filter bodyMarker).length ≤ 1 ∧
    if (words false hd).head? == some "asm" then Staged.Payload sg cg path src xs
    else Indented (active true xs) ∧ active true xs ≠ [] ∧ ∀ v ∈ active true xs, Item sg cg path v ∨ bodyMarker v

def fragment (c : Closed sg) (cg : Rules) (path hd src xs) : Decidable (Fragment sg cg path hd src xs) := by
  letI := sentence c "fragment-header" path hd .mixed
  letI : DecidablePred (Item sg cg path) := item c cg path
  letI := Staged.payload c cg path src xs
  unfold Fragment
  split <;> infer_instance

end ViveProofs.CoreSyntax.Composition
