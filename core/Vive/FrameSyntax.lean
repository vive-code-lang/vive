import Vive.Frontend.Frames

/-! Library storage descriptions exist only while elaborating source. The
    machine sees typed slots and checked cuts. -/
namespace Vive.FrameSyntax

open SourceSlots (Field)

/-- Physical slots always occur in their declared order, irrespective of how a
    state spells its live fields. -/
def Frame.layout (f : Frame) (names : List String) : List String :=
  Analysis.withMembers names.length names (f.fields.map Field.name).filter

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
    have absent : live ∉ rest.map Prod.snd ↔ rest.find? (fun state => state.2 == live) = none := by
      simp only [List.find?_eq_none,List.mem_map,not_exists,not_and,beq_iff_eq]
    simp only [checkStateLayouts,List.map_cons,List.nodup_cons,absent]
    cases rest.find? (fun state => state.2 == live) <;> simp [ih]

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

def resolve (frames : List Frame) (word : String) : Result Use := do
  let (name,state) ← reference word
  let some f := frames.find? (·.name == name) | throw s!"unknown frame '{name}'"
  return ⟨f,← f.select state⟩

/-- Without a selected state every typed member is live. -/
@[inline] def Use.active (u : Use) (f : Field) (selected := (u.selected.getD []).contains) :=
  (u.selected.isNone || selected f.name) && f.type.isSome

abbrev Frame.hides (f : Frame) (origin name : String) (exposed := f.exposed.contains) :=
  f.origin != origin && !exposed name

@[inline] def cutPart (frames : List Frame) (w : String) (name : Frame → String → String := fun _ => id) : Result (List String) := do
  if Source.hasMarker w '%' then
    let frame := (← resolve frames w).frame
    return frame.fields.map fun f => name frame f.name
  return [w]

/-- Named storage in an explicit call/fork cut occupies its physical slots. -/
@[inline] def cutTokens (frames : List Frame) (words : List String) (name : Frame → String → String := fun _ => id) :=
  words.flatMapM fun w => cutPart frames w name

end Vive.FrameSyntax

