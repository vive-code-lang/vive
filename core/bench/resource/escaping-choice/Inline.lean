import Std.Tactic

/-! A proposed binary sum for movable payloads. The present Core library uses
two buffers. This model checks a direct tagged representation separately. -/

namespace Vive.InlineChoice

inductive Op where
  | putLeft | putRight | select
  deriving DecidableEq, Repr

inductive Edge where
  | next | left | right
  deriving DecidableEq, Repr

/-- The surrounding caller frame is untouched. The three named places may
contain unrelated live values, which an introduction must preserve. -/
structure Places (L R S : Type) where
  left : Option L
  right : Option R
  stored : Option S

abbrev Frame (L R : Type) := Places L R (Sum L R)

def admitted (op : Op) (s : Frame L R) : Bool :=
  match op with
  | .putLeft => s.left.isSome && s.stored.isNone
  | .putRight => s.right.isSome && s.stored.isNone
  | .select => s.left.isNone && s.right.isNone && s.stored.isSome

inductive Step : Op → Frame L R → Edge → Frame L R → Prop where
  | putLeft (l : L) (other : Option R) :
      Step .putLeft ⟨some l, other, none⟩ .next ⟨none, other, some (.inl l)⟩
  | putRight (r : R) (other : Option L) :
      Step .putRight ⟨other, some r, none⟩ .next ⟨other, none, some (.inr r)⟩
  | takeLeft (l : L) :
      Step .select ⟨none, none, some (.inl l)⟩ .left ⟨some l, none, none⟩
  | takeRight (r : R) :
      Step .select ⟨none, none, some (.inr r)⟩ .right ⟨none, some r, none⟩

/-- Occupancy checking decides exactly when the typed instruction can run.
The selected edge depends on the value; its set of valid moves is static. -/
theorem admitted_iff (op : Op) (s : Frame L R) :
    admitted op s = true ↔ ∃ e t, Step op s e t := by
  constructor
  · intro h
    rcases s with ⟨l, r, v⟩
    cases op with
    | putLeft =>
      cases l <;> cases v <;> simp [admitted] at h
      exact ⟨_, _, .putLeft _ _⟩
    | putRight =>
      cases r <;> cases v <;> simp [admitted] at h
      exact ⟨_, _, .putRight _ _⟩
    | select =>
      cases l <;> cases r <;> cases v <;> simp [admitted] at h
      rename_i v
      cases v with
      | inl a => exact ⟨_, _, .takeLeft a⟩
      | inr b => exact ⟨_, _, .takeRight b⟩
  · rintro ⟨e, t, step⟩
    cases step <;> rfl

theorem unique {s t₁ t₂ : Frame L R} (first : Step op s e₁ t₁) (second : Step op s e₂ t₂) :
    e₁ = e₂ ∧ t₁ = t₂ := by
  cases first <;> cases second <;> exact ⟨rfl, rfl⟩

private def weight (f : α → Nat) : Option α → Nat
  | none => 0
  | some x => f x

/-- Pick any one resource identity and count its occurrences using the
payload-specific functions. The statement quantifies over all such counts. -/
def inventory (left : L → Nat) (right : R → Nat) (s : Frame L R) : Nat :=
  weight left s.left + weight right s.right + weight (Sum.elim left right) s.stored

theorem inventory_preserved {s t : Frame L R} (step : Step op s e t) (left : L → Nat) (right : R → Nat) :
    inventory left right s = inventory left right t := by
  cases step <;> simp [inventory, weight, Sum.elim] <;> omega

/-- A hidden branch can escape only when either possible arm can. A match
recovers the individual arm type and its own root requirements. -/
inductive Shape (Root : Type) where
  | owned
  | anchored (root : Root)
  | either (left right : Shape Root)

def Shape.needs (s : Shape Root) (k : Root) : Prop :=
  match s with
  | .owned => False
  | .anchored r => r = k
  | .either l r => l.needs k ∨ r.needs k

def Shape.fits (s : Shape Root) (live : Root → Prop) : Prop :=
  ∀ k, s.needs k → live k

theorem fits_either (l r : Shape Root) (live : Root → Prop) :
    (l.either r).fits live ↔ l.fits live ∧ r.fits live := by
  constructor
  · intro h
    exact ⟨fun k hk => h k (.inl hk), fun k hk => h k (.inr hk)⟩
  · rintro ⟨hl, hr⟩ k (hk | hk)
    exact hl k hk
    exact hr k hk

theorem scoped_alternative (root : Root) :
    (Shape.either (.anchored root) .owned).fits (· = root) ∧
    ¬ (Shape.either (.anchored root) .owned).fits (fun _ => False) ∧
    (Shape.owned : Shape Root).fits (fun _ => False) := by
  refine ⟨?_, ?_, fun _ h => h⟩
  · rintro k (h | h)
    · exact h.symm
    · exact h.elim
  · intro h
    exact h root (.inl rfl)

/-- The chosen value carries one arm. A stored alternative hides which one. -/
inductive Resident (Root Payload : Type) : Shape Root → Type where
  | owned (v : Payload) : Resident Root Payload .owned
  | anchored (k : Root) (v : Payload) : Resident Root Payload (.anchored k)
  | left {l r} (v : Resident Root Payload l) : Resident Root Payload (.either l r)
  | right {l r} (v : Resident Root Payload r) : Resident Root Payload (.either l r)

def Resident.uses (v : Resident Root Payload s) (k : Root) : Prop :=
  match v with
  | .owned _ => False
  | .anchored r _ => r = k
  | .left x => x.uses k
  | .right x => x.uses k

/-- Every root the selected payload can actually use remains live wherever
the hidden value's type is admitted, at arbitrary nesting depth. -/
theorem live_roots (v : Resident Root Payload s) (fits : s.fits live) :
    v.uses k → live k := by
  induction v with
  | owned _ => exact False.elim
  | anchored r _ => exact fits k
  | left v ih => exact ih ((fits_either _ _ _).mp fits).1
  | right v ih => exact ih ((fits_either _ _ _).mp fits).2

inductive Arm where
  | left | right
  deriving DecidableEq, Repr

def Arm.tag : Arm → UInt8
  | .left => 0
  | .right => 1

/-- A pure scalar product may initialize a spare machine word on its short
arm. Selecting that arm never observes the second word. -/
def observeWords (arm : Arm) (first second : UInt64) : Sum UInt64 (UInt64 × UInt64) :=
  match arm with
  | .left => .inl first
  | .right => .inr (first, second)

theorem initialize_spare_word (arm : Arm) (first second spare : UInt64) :
    observeWords arm first (if arm = .right then second else spare) =
      observeWords arm first second := by
  cases arm <;> rfl

/-- The active field is ghost information about what was last stored in
the overlapping payload area. Only the tag is explicit in emitted C. -/
structure Carrier (L R : Type) where
  tag : UInt8
  active : Sum L R

def encode : Sum L R → Carrier L R
  | .inl l => ⟨Arm.left.tag, .inl l⟩
  | .inr r => ⟨Arm.right.tag, .inr r⟩

def encodeFrame (s : Frame L R) : Places L R (Carrier L R) :=
  ⟨s.left, s.right, s.stored.map encode⟩

def lowered : Op → Places L R (Carrier L R) → Option (Edge × Places L R (Carrier L R))
  | .putLeft, ⟨some l, other, none⟩ => some (.next, ⟨none, other, some (encode (.inl l))⟩)
  | .putRight, ⟨other, some r, none⟩ => some (.next, ⟨other, none, some (encode (.inr r))⟩)
  | .select, ⟨none, none, some ⟨tag, .inl l⟩⟩ =>
      if tag == Arm.left.tag then some (.left, ⟨some l, none, none⟩) else none
  | .select, ⟨none, none, some ⟨tag, .inr r⟩⟩ =>
      if tag == Arm.right.tag then some (.right, ⟨none, some r, none⟩) else none
  | _, _ => none

/-- Every typed move selects the same edge and leaves exactly the encoded
successor places. No allocator or failure edge is part of this transition. -/
theorem lowered_agrees {s t : Frame L R} (step : Step op s e t) :
    lowered op (encodeFrame s) = some (e, encodeFrame t) := by
  cases step <;> rfl

/-- Emit the layout and the three straight-line operations for two concrete
C payload types. The caller only receives a carrier through an introduction. -/
def header (name left right : String) : String :=
  let ltag := toString Arm.left.tag
  let rtag := toString Arm.right.tag
  String.intercalate "\n" [
    "#include <stdint.h>",
    "typedef struct {",
    "    uint8_t tag;",
    "    union { " ++ left ++ " left; " ++ right ++ " right; } payload;",
    "} " ++ name ++ ";",
    "static inline " ++ name ++ " " ++ name ++ "_left(" ++ left ++ " x) {",
    "    return (" ++ name ++ "){.tag = " ++ ltag ++ ", .payload.left = x};",
    "}",
    "static inline " ++ name ++ " " ++ name ++ "_right(" ++ right ++ " x) {",
    "    return (" ++ name ++ "){.tag = " ++ rtag ++ ", .payload.right = x};",
    "}",
    "static inline uint8_t " ++ name ++ "_take(" ++ name ++ " x, " ++ left ++ " *left, " ++ right ++ " *right) {",
    "    if (x.tag == " ++ ltag ++ ") { *left = x.payload.left; return " ++ ltag ++ "; }",
    "    *right = x.payload.right;",
    "    return " ++ rtag ++ ";",
    "}", ""]

end Vive.InlineChoice

#print axioms Vive.InlineChoice.admitted_iff
#print axioms Vive.InlineChoice.unique
#print axioms Vive.InlineChoice.inventory_preserved
#print axioms Vive.InlineChoice.fits_either
#print axioms Vive.InlineChoice.scoped_alternative
#print axioms Vive.InlineChoice.live_roots
#print axioms Vive.InlineChoice.initialize_spare_word
#print axioms Vive.InlineChoice.lowered_agrees

def main : List String → IO Unit
  | [name, left, right, path] => IO.FS.writeFile path (Vive.InlineChoice.header name left right)
  | _ => throw (IO.userError "expected the carrier name, left C type, right C type and output path")

