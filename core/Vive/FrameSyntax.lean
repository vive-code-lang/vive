import Vive.Analysis.NameIndex
import Vive.Frontend.Frames
import Vive.Identifier.Distinct

/-! Library storage descriptions exist only while elaborating source. The
    machine sees typed slots and checked cuts. -/
namespace Vive.FrameSyntax

open SourceSlots (Field)

private def ordered (fields names : List String) :=
  Analysis.withMembers names.length names fields.filter

/-- Physical slots always occur in their declared order, irrespective of how a
    state spells its live fields. -/
def Frame.layout (f : Frame) := ordered (f.fields.map Field.name)

theorem Frame.layout_eq_iff (f : Frame) (a b : List String) :
    f.layout a = f.layout b ↔ ∀ n ∈ f.fields.map Field.name, n ∈ a ↔ n ∈ b := by
  constructor
  · intro same n field
    simpa [Frame.layout,ordered,field] using congrArg (n ∈ ·) same
  · intro agree
    apply List.filter_congr
    intro n field
    exact Bool.eq_iff_iff.mpr (by simpa using agree n field)

/-- Frame state names abbreviate physical layouts. Distinct protocol phases
    with the same live fields require nominal resource types. -/
def Frame.checkLayouts (f : Frame) : Result Unit :=
  match f.states with
  | [] | [_] => .ok ()
  | states =>
    let fields := f.fields.map Field.name
    let layouts := states.map fun s => ordered fields s.2
    match duplicate? layouts with
    | none => .ok ()
    | some live =>
      let names := (states.zip layouts).filterMap fun (s,slots) => if slots == live then some s.1 else none
      let pair := "' and '".intercalate (names.take 2).reverse
      .error s!"frame {f.name} states '{pair}' have the same live fields. Use a resource type for distinct protocol phases."

theorem Frame.checkLayouts_ok_iff (f : Frame) : f.checkLayouts = .ok () ↔
    (f.states.map fun s => f.layout s.2).Nodup := by
  unfold Frame.checkLayouts
  split <;> simp_all
  rw [←duplicate?_none]
  split <;> simp_all [Frame.layout]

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

@[inline] def cutPart (frames : Index) (w : String)
    (labels : Frame → Analysis.NameIndex String := fun _ => ⟨id⟩) : Result (List String) := do
  if Source.hasMarker w '%' then
    let frame := (← resolve frames w).frame
    let names := labels frame
    return frame.fields.map fun f => names.get f.name
  return [w]

/-- Named storage in an explicit call/fork cut occupies its physical slots. -/
abbrev cutTokens (frames : Index) (words : List String)
    (labels : Frame → Analysis.NameIndex String := fun _ => ⟨id⟩)
    (key : String → String := id) :=
  words.flatMapM fun w => cutPart frames (key w) labels

end Vive.FrameSyntax

