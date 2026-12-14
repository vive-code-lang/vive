import Vive.Analysis.NameIndex
import Vive.FrameSyntax.States

/-! Library storage descriptions exist only while elaborating source. The
    machine sees typed slots and checked cuts. -/
namespace Vive.FrameSyntax

open SourceSlots (Field)

structure Use where
  frame : Frame
  selected : Option (List String)

/-- Read a reference after its initial % marker. -/
def reference (word : String) : Result (String × Option String) :=
  match Source.splitFields (word.drop 1) '.' with
  | [name] => .ok (name,none)
  | [name,state] => .ok (name,some state)
  | _ => .error s!"invalid frame reference '{word}'"

def Frame.select (f : Frame) : Option String → Result (Option (List String))
  | none => .ok none
  | some "empty" => .ok (some [])
  | some state => match f.states.lookup state with
    | some names => .ok (some names)
    | none => .error s!"unknown state '{state}' of frame {f.name}"

/-- Lexical lookup retains the first matching declaration. -/
structure Index where
  layouts : List Frame
  lookup : String → Option Frame := fun key => layouts.find? (·.key == key)
  first : lookup = (Analysis.NameIndex.first Frame.key layouts).get := by rfl

instance : Coe (List Frame) Index := ⟨fun layouts => {layouts}⟩

def index (fs : List Frame) : Index :=
  ⟨fs,(Analysis.NameIndex.first Frame.key fs).get,rfl⟩

def resolve (frames : Index) (word : String) : Result Use := do
  let (name,state) ← reference word
  let some f := frames.lookup name | throw s!"unknown frame '{name}'"
  return ⟨f,← f.select state⟩

/-- Without a selected state every typed member is live. -/
@[inline] def Use.active (u : Use) (f : Field) (selected := (u.selected.getD []).contains) :=
  (u.selected.isNone || selected f.name) && f.type.isSome

abbrev Frame.hides (f : Frame) (origin name : String) :=
  f.origin != origin && !f.exposed.contains name

/-- Worker declarations already use issued keys. A suffix selects
    live places there. An operand carries just the storage key. -/
abbrev storageKey (marker : String) := marker.takeWhile (· != '.')

@[inline] def cutPart (frames : Index) (w : String)
    (labels : Frame → Analysis.NameIndex String := fun _ => ⟨id⟩) : Result (List String) := do
  if Source.hasMarker w '%' then
    let use ← resolve frames w
    if use.selected.isSome then
      throw s!"the frame operand for '{use.frame.name}' passes every slot. Omit the state suffix."
    let names := labels use.frame
    return use.frame.fields.map fun f => names.get f.name
  return [w]

/-- Named storage in an explicit call/fork cut occupies its physical slots. -/
abbrev cutTokens (frames : Index) (words : List String)
    (labels : Frame → Analysis.NameIndex String := fun _ => ⟨id⟩)
    (key : String → String := id) :=
  words.flatMapM fun w => cutPart frames (key w) labels

end Vive.FrameSyntax

