import Vive.FrameCalls
import Vive.SourceSlots

/-! Library storage descriptions exist only while elaborating source. The
    machine still sees the same word/owner/vacant slots and checked cuts. -/
namespace Vive.FrameSyntax

abbrev Result := Except String

open SourceSlots (Field)

structure Frame where
  name : String
  origin : String
  fields : List Field
  exposed : List String := []
  states : List (String × List String) := []
  deriving Inhabited, Repr

def declare (origin name : String) (spec : List String) : Result Frame := do
  let fields ← spec.mapM SourceSlots.parse
  if fields.isEmpty then throw "a frame needs at least one field"
  unless (fields.map Field.name).Nodup do throw s!"duplicate field in frame {name}"
  return ⟨← SourceSlots.identifier name, origin, fields, [], []⟩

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

def clause (f : Frame) (words : List String) : Result Frame := do
  let members := fun (xs : List String) => do
    unless xs.Nodup && xs.all (fun n => f.fields.any (·.name == n)) do
      throw s!"unknown or repeated field in frame {f.name}"
  match words with
  | "expose" :: names =>
    let exposed := f.exposed ++ names
    members exposed
    unless exposed.all (fun n => f.fields.any (fun s => s.name == n && s.kind == .word)) do
      throw "only word fields can be exposed as arguments"
    return {f with exposed}
  | "state" :: name :: names =>
    discard <| SourceSlots.identifier name
    members names
    if name == "empty" || f.states.any (·.1 == name) then throw s!"duplicate frame state '{name}'"
    return {f with states := (name, names) :: f.states}
  | _ => throw "expected 'expose <fields>', 'state <name> <live fields>' or 'end'"

private structure Use where
  frame : Frame
  live : List String

private def resolve (frames : List Frame) (word : String) : Result Use := do
  let (name, state) ← match (word.drop 1).splitOn "." with
    | [name] => pure (name, none)
    | [name, state] => pure (name, some state)
    | _ => throw s!"invalid frame reference '{word}'"
  let some f := frames.find? (·.name == name) | throw s!"unknown frame '{name}'"
  let live ← match state with
    | none => pure (f.fields.map Field.name)
    | some "empty" => pure []
    | some s => match f.states.lookup s with
      | some xs => pure xs
      | none => throw s!"unknown state '{s}' of frame {name}"
  return ⟨f, live⟩

private def spell (u : Use) (f : Field) : String :=
  if u.live.contains f.name then f.token else f.name

structure Entry where
  tokens : List String
  slots : List FrameCalls.Slot

def entry (frames : List Frame) (words : List String) : Result Entry := do
  let mut tokens := #[]
  let mut slots := #[]
  for w in words do
    if w.startsWith "%" then
      let u ← resolve frames w
      for (field, i) in u.frame.fields.zipIdx do
        tokens := tokens.push (spell u field)
        slots := slots.push ⟨field.name, some (u.frame.name, i)⟩
    else
      tokens := tokens.push w
      unless w == "-" || w.startsWith "@" do
        slots := slots.push ⟨(w.splitOn ":").head!, none⟩
  return ⟨tokens.toList, slots.toList⟩

private def hidden (frames : List Frame) (caller : FrameCalls.Proc) (s : FrameCalls.Slot) : Option String := do
  let (brand, _) ← s.brand
  let f ← frames.find? (·.name == brand)
  guard (f.origin != caller.origin && !f.exposed.contains s.name)
  return brand

/-- Hide a private name in the primitive resolver without moving its register.
    The lexer never produces the empty token. Cuts still see the full frame. -/
def visible (frames : List Frame) (caller : FrameCalls.Proc) : List String :=
  caller.slots.map fun s => if (hidden frames caller s).isSome then "" else s.name

/-- An exit may describe an existing frame's physical state, but cannot
    relabel the caller's storage or advertise a different layout. -/
def exitTokens (frames : List Frame) (caller : FrameCalls.Proc) (words : List String) : Result (List String) := do
  let mut tokens := #[]
  for w in words do
    if w.startsWith "%" then
      let u ← resolve frames w
      for (field, i) in u.frame.fields.zipIdx do
        unless caller.slots.any (fun s => s.name == field.name && s.brand == some (u.frame.name, i)) do
          throw s!"frame mismatch in result '{w}'"
        tokens := tokens.push (spell u field)
    else
      let name := (w.splitOn ":").head!
      if let some s := caller.slots.find? (·.name == name) then
        if let some brand := hidden frames caller s then throw s!"private field '{name}' of frame {brand}"
      tokens := tokens.push w
  return tokens.toList

/-- Named storage in an explicit call/fork cut occupies its physical slots. -/
def cutTokens (frames : List Frame) (words : List String) : Result (List String) := do
  let mut tokens := #[]
  for w in words do
    if w.startsWith "%" then
      let u ← resolve frames w
      for f in u.frame.fields do tokens := tokens.push f.name
    else
      tokens := tokens.push w
  return tokens.toList

end Vive.FrameSyntax
