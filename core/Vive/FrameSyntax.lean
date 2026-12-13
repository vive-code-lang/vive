import Vive.FrameCalls
import Vive.Frontend.Frames

/-! Library storage descriptions exist only while elaborating source. The
    machine still sees the same word/owner/vacant slots and checked cuts. -/
namespace Vive.FrameSyntax

open SourceSlots (Field)

/-- Physical slots always occur in their declared order, irrespective of how a
    state spells its live fields. -/
def Frame.layout (f : Frame) (names : List String) : List String :=
  (f.fields.map Field.name).filter names.contains

theorem Frame.layout_eq_iff (f : Frame) (a b : List String) :
    f.layout a = f.layout b ↔ ∀ n ∈ f.fields.map Field.name, n ∈ a ↔ n ∈ b := by
  constructor
  · intro same n field
    have present : n ∈ f.layout a ↔ n ∈ f.layout b := same ▸ Iff.rfl
    simpa [Frame.layout, field] using present
  · intro agree
    apply List.filter_congr
    intro n field
    exact Bool.eq_iff_iff.mpr (by simpa using agree n field)

private def checkStateLayouts (frame : String) : List (String × List String) → Result Unit
  | [] => .ok ()
  | (name, live) :: rest =>
    match rest.find? (fun state => state.2 == live) with
    | some (other, _) => .error s!"frame {frame} states '{other}' and '{name}' have the same live fields. Use a resource type for distinct protocol phases."
    | none => checkStateLayouts frame rest

private theorem checkStateLayouts_ok_iff (frame : String) (states : List (String × List String)) :
    checkStateLayouts frame states = .ok () ↔ (states.map Prod.snd).Nodup := by
  induction states with
  | nil => simp [checkStateLayouts]
  | cons state rest ih =>
    obtain ⟨name, live⟩ := state
    cases found : rest.find? (fun state => state.2 == live) with
    | none =>
      have absent : live ∉ rest.map Prod.snd := by
        intro member
        obtain ⟨prior, priorMem, eq⟩ := List.mem_map.mp member
        exact (List.find?_eq_none.mp found prior priorMem) (by simpa using eq)
      simp [checkStateLayouts, found, ih, absent]
    | some prior =>
      have sameLayout : (prior.2 == live) = true := List.find?_some (p := fun (state : String × List String) => state.2 == live) found
      have present : live ∈ rest.map Prod.snd := List.mem_map.mpr
        ⟨prior, List.mem_of_find?_eq_some found, eq_of_beq sameLayout⟩
      obtain ⟨_, _⟩ := prior
      simp [checkStateLayouts, found, present]

/-- Frame state names abbreviate physical layouts. Distinct protocol phases
    with the same live fields require nominal resource types. -/
def Frame.checkLayouts (f : Frame) : Result Unit :=
  checkStateLayouts f.name (f.states.map fun (name, names) => (name, f.layout names))

theorem Frame.checkLayouts_ok_iff (f : Frame) : f.checkLayouts = .ok () ↔
    (f.states.map fun s => f.layout s.2).Nodup := by
  simp [Frame.checkLayouts, checkStateLayouts_ok_iff, List.map_map, Function.comp_def]

structure Use where
  frame : Frame
  selected : Option (List String)

/-- Read a reference after its initial % marker. -/
def reference (word : String) : Result (String × Option String) :=
  match (word.drop 1).splitOn "." with
  | [name] => .ok (name,none)
  | [name,state] => .ok (name,some state)
  | _ => .error s!"invalid frame reference '{word}'"

def Frame.select (f : Frame) : Option String → Result (Option (List String))
  | none => .ok none
  | some "empty" => .ok (some [])
  | some state => match f.states.lookup state with
    | some names => .ok (some names)
    | none => .error s!"unknown state '{state}' of frame {f.name}"

def resolve (frames : List Frame) (word : String) : Result Use := do
  let (name,state) ← reference word
  let some f := frames.find? (·.name == name) | throw s!"unknown frame '{name}'"
  return ⟨f,← f.select state⟩

/-- Without a selected state every declared member keeps its kind. -/
def Use.active (u : Use) (f : Field) := u.selected.all (·.contains f.name) && f.kind != .vacant

def Frame.slots (f : Frame) : List FrameCalls.Slot :=
  f.fields.zipIdx.map fun (field,i) => {name := field.name, brand := some (f.name,i)}

def entryPart (frames : List Frame) (w : String) : Result (List FrameCalls.Slot) := do
  if "%".isPrefixOf w then return (← resolve frames w).frame.slots
  return if w == "-" || "@".isPrefixOf w then [] else [⟨(w.splitOn ":").head!,none⟩]

def entry (frames : List Frame) (words : List String) :=
  words.flatMapM (entryPart frames)

def hidden (frames : List Frame) (caller : FrameCalls.Proc) (s : FrameCalls.Slot) : Option String := do
  let (brand, _) ← s.brand
  let f ← frames.find? (·.name == brand)
  guard (f.origin != caller.origin && !f.exposed.contains s.name)
  return brand

/-- Hide a private name in the primitive resolver without moving its register.
    The lexer never produces the empty token. Cuts still see the full frame. -/
@[inline] def visible (frames : List Frame) (caller : FrameCalls.Proc) (s : FrameCalls.Slot) : String :=
  if (hidden frames caller s).isSome then "" else s.name

/-- Every member has a distinct ordinal. In declaration order each
    match removes the first remaining slot. -/
def Frame.present (f : Frame) (caller : FrameCalls.Proc) :=
  let members := caller.slots.filter fun s => s.brand.any (·.1 == f.name)
  (members.foldl List.erase f.slots).isEmpty

/-- Validate the brand of the complete cut before rendering a selected state. -/
@[inline] def exitPart (frames : List Frame) (caller : FrameCalls.Proc) (w : String)
    (render : Use → List String) : Result (List String) := do
  if "%".isPrefixOf w then
    let u ← resolve frames w
    unless u.frame.present caller do throw s!"frame mismatch in result '{w}'"
    return render u
  else
    let name := (w.splitOn ":").head!
    if let some s := caller.slots.find? (·.name == name) then
      if let some brand := hidden frames caller s then throw s!"private field '{name}' of frame {brand}"
    return [w]

/-- An exit may describe an existing frame's physical state, but cannot
    relabel the caller's storage or advertise a different layout. -/
@[inline] def exitTokens (frames : List Frame) (caller : FrameCalls.Proc) (words : List String)
    (render : Use → List String) : Result (List String) :=
  words.flatMapM fun w => exitPart frames caller w render

@[inline] def cutPart (frames : List Frame) (w : String) (name : String → String := id) : Result (List String) := do
  if "%".isPrefixOf w then return (← resolve frames w).frame.fields.map fun f => name f.name
  return [w]

/-- Named storage in an explicit call/fork cut occupies its physical slots. -/
@[inline] def cutTokens (frames : List Frame) (words : List String) (name : String → String := id) :=
  words.flatMapM fun w => cutPart frames w name

end Vive.FrameSyntax

