import Std

/-! Sparse typed storage: a hole owns nothing and an occupied slot owns one
whole element. This model covers element custody, not the native allocator,
hash/ring placement policy or correspondence to emitted C. -/
namespace Vive.OwnedSlots

abbrev Slots (α : Type) := List (Option α)

/-- Insert vacant slots at a cut, preserving all old slots in physical order. -/
def openGap (s : Slots α) (cut width : Nat) : Slots α :=
  s.take cut ++ List.replicate width none ++ s.drop cut

theorem openGap_size (s : Slots α) (cut width : Nat) :
    (openGap s cut width).length = s.length + width := by
  simp [openGap]
  omega

theorem openGap_at_cut (before after : Slots α) (width : Nat) :
    openGap (before ++ after) before.length width = before ++ List.replicate width none ++ after := by
  simp [openGap]

private theorem filter_holes (width : Nat) :
    (List.replicate width (none : Option α)).filterMap id = [] := by
  induction width with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Every resident, including a resource with no implicit disposer, stays in order. -/
theorem openGap_residents (s : Slots α) (cut width : Nat) :
    (openGap s cut width).filterMap id = s.filterMap id := by
  calc
    _ = (s.take cut).filterMap id ++ (s.drop cut).filterMap id := by
      simp [openGap, List.filterMap_append, filter_holes]
    _ = _ := by rw [← List.filterMap_append, List.take_append_drop]

/-- When a full ring grows at its head, its suffix and prefix still give the
    original logical sequence. The new vacant range lies between them. -/
theorem openGap_ring_order (before after : Slots α) (width : Nat) :
    let grown := openGap (before ++ after) before.length width
    grown.drop (before.length + width) ++ grown.take before.length = after ++ before := by
  simp [openGap_at_cut, List.append_assoc]

/-- Return the input on refusal, whether the slot is occupied or out of bounds. -/
def put (s : Slots α) (i : Nat) (x : α) : Slots α × Option α :=
  match s[i]? with
  | some none => (s.set i (some x), none)
  | _ => (s, some x)

/-- Taking a hole or an out-of-bounds slot leaves the original bank intact. -/
def take (s : Slots α) (i : Nat) : Slots α × Option α :=
  match s[i]? with
  | some (some x) => (s.set i none, some x)
  | _ => (s, none)

theorem put_refused {s : Slots α} {i : Nat} (x : α) (h : s[i]? ≠ some none) :
    put s i x = (s, some x) := by
  cases hcell : s[i]? with
  | none => simp [put, hcell]
  | some cell => cases cell <;> simp_all [put]

theorem take_refused {s : Slots α} {i : Nat} (h : (s[i]?).join = none) :
    take s i = (s, none) := by
  cases hcell : s[i]? with
  | none => simp [take, hcell]
  | some cell => cases cell <;> simp_all [take]

theorem put_into_hole {s : Slots α} {i : Nat} (x : α) (h : s[i]? = some none) :
    (put s i x).2 = none ∧ (put s i x).1[i]? = some (some x) := by
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp h
  simp [put, h, List.getElem?_set_self bound]

theorem take_once {s : Slots α} {i : Nat} {x : α} (h : s[i]? = some (some x)) :
    (take s i).2 = some x ∧ take (take s i).1 i = ((take s i).1, none) := by
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp h
  simp [take, h, List.getElem?_set_self bound]

def cellMass (w : α → Nat) : Option α → Nat
  | none => 0
  | some x => w x

/-- Choose the weight as the number of occurrences of any particular owned
token in a record. Equality for every weight then preserves token multiplicity,
even when moving records changes their order in the bank. -/
def held (w : α → Nat) (s : Slots α) : Nat :=
  (s.map (cellMass w)).sum

private theorem set_balance (w : α → Nat) (s : Slots α) (i : Nat) (old new : Option α)
    (h : s[i]? = some old) :
    held w (s.set i new) + cellMass w old = held w s + cellMass w new := by
  induction s generalizing i with
  | nil => simp at h
  | cons first rest ih =>
    cases i with
    | zero => simp at h; subst first; simp [List.set, held]; omega
    | succ j =>
      have balance := ih j (by simpa using h)
      simp [List.set, held] at balance ⊢
      omega

/-- The sparse bank and the caller own exactly the same tokens on either edge. -/
theorem put_conserves (w : α → Nat) (s : Slots α) (i : Nat) (x : α) :
    held w (put s i x).1 + cellMass w (put s i x).2 = held w s + w x := by
  cases h : s[i]? with
  | none => simp [put, h, cellMass]
  | some cell =>
    cases cell with
    | none => simpa [put, h, cellMass] using set_balance w s i none (some x) h
    | some y => simp [put, h, cellMass]

theorem take_conserves (w : α → Nat) (s : Slots α) (i : Nat) :
    held w (take s i).1 + cellMass w (take s i).2 = held w s := by
  cases h : s[i]? with
  | none => simp [take, h, cellMass]
  | some cell =>
    cases cell with
    | none => simp [take, h, cellMass]
    | some x => simpa [take, h, cellMass] using set_balance w s i (some x) none h

private def movable (source target : Option (Option α)) : Option α :=
  match source, target with
  | some (some x), some none => some x
  | _, _ => none

private theorem movable_iff (source target : Option (Option α)) (x : α) :
    movable source target = some x ↔ source = some (some x) ∧ target = some none := by
  rcases source with _ | (_ | value) <;>
    rcases target with _ | (_ | other) <;> simp [movable]

/-- Distinct banks: check both indices before transferring the element; neither
bank changes on refusal. There is no allocation and no drop at the destination. -/
def move (src : Slots α) (fromSlot : Nat) (dst : Slots α) (toSlot : Nat) :
    Bool × Slots α × Slots α :=
  match movable src[fromSlot]? dst[toSlot]? with
  | some x => (true, src.set fromSlot none, dst.set toSlot (some x))
  | none => (false, src, dst)

theorem move_result (w : α → Nat) (src : Slots α) (i : Nat) (dst : Slots α) (j : Nat) :
    match move src i dst j with
    | (true, rest, next) => held w rest + held w next = held w src + held w dst
    | (false, old, other) => old = src ∧ other = dst := by
  cases hs : movable src[i]? dst[j]? with
  | none => simp [move, hs]
  | some x =>
    obtain ⟨source, target⟩ := (movable_iff _ _ _).mp hs
    have release := set_balance w src i (some x) none source
    have acquire := set_balance w dst j none (some x) target
    simp only [move, hs]
    simp [cellMass] at release acquire
    omega

/-- Backshift in one bank. Check the destination on the original state, so a
move to the same index always refuses rather than vacating and refilling it. -/
def relocate (s : Slots α) (i j : Nat) : Bool × Slots α :=
  match movable s[i]? s[j]? with
  | some x => (true, (s.set i none).set j (some x))
  | none => (false, s)

theorem relocate_result (w : α → Nat) (s : Slots α) (i j : Nat) :
    match relocate s i j with
    | (true, after) => i ≠ j ∧ held w after = held w s
    | (false, old) => old = s := by
  cases hs : movable s[i]? s[j]? with
  | none => simp [relocate, hs]
  | some x =>
    obtain ⟨source, target⟩ := (movable_iff _ _ _).mp hs
    have diff : i ≠ j := by rintro rfl; simp_all
    have release := set_balance w s i (some x) none source
    have hole : (s.set i none)[j]? = some none := (List.getElem?_set_ne diff).trans target
    have acquire := set_balance w (s.set i none) j none (some x) hole
    simp [cellMass] at release acquire
    simp only [relocate, hs]
    exact ⟨diff, by omega⟩

theorem relocate_same (s : Slots α) (i : Nat) : relocate s i i = (false, s) := by
  cases hs : movable s[i]? s[i]? with
  | none => simp [relocate, hs]
  | some x => obtain ⟨h, h'⟩ := (movable_iff _ _ _).mp hs; simp_all

/-- Drop each occupied slot in index order, skipping every hole. The consumed
bank is empty, so calling drop again emits no receipts. -/
def dispose (release : α → List τ) (s : Slots α) : Slots α × List τ :=
  ([], s.flatMap (fun cell => cell.toList.flatMap release))

theorem dispose_exact [BEq τ] [LawfulBEq τ] (release : α → List τ) (s : Slots α) (token : τ) :
    (dispose release s).2.count token = held (fun x => (release x).count token) s := by
  induction s with
  | nil => rfl
  | cons first rest ih =>
    cases first <;> simp [dispose, held, cellMass] at ih ⊢ <;> omega

/- A library supplies the destination index for each live element. Hash
collisions and ring order belong to its placement plan; this substrate
rejects a plan trying to overwrite a destination or address past its end. -/
private def scatter (target : Nat → α → Nat) (i : Nat) (src dst : Slots α) : Option (Slots α) :=
  match src with
  | [] => some dst
  | none :: rest => scatter target (i+1) rest dst
  | some x :: rest =>
    match put dst (target i x) x with
    | (next, none) => scatter target (i+1) rest next
    | (_, some _) => none

private theorem scatter_balance (w : α → Nat) (target : Nat → α → Nat) (i : Nat)
    (src dst after : Slots α) (ok : scatter target i src dst = some after) :
    held w after = held w src + held w dst := by
  induction src generalizing i dst with
  | nil =>
    have same : dst = after := by simpa [scatter] using ok
    simp [← same, held]
  | cons first rest ih =>
    cases first with
    | none =>
      simpa [held, cellMass] using ih (i+1) dst (by simpa [scatter] using ok)
    | some x =>
      cases hput : put dst (target i x) x with
      | mk next back =>
        cases back with
        | some y => simp [scatter, hput] at ok
        | none =>
          have moved := put_conserves w dst (target i x) x
          simp [hput, cellMass] at moved
          have later := ih (i+1) next (by simpa [scatter, hput] using ok)
          simp [held, cellMass] at moved later ⊢
          omega

inductive Migration (α : Type) where
  | moved (dest : Slots α)
  | refused (original : Slots α)

def migrate (src : Slots α) (offer : Option Nat) (target : Nat → α → Nat) : Migration α :=
  match offer with
  | none => .refused src
  | some n =>
    match scatter target 0 src (List.replicate n none) with
    | none => .refused src
    | some dest => .moved dest

/-- Refused allocation or placement preserves the source. A completed
migration moves the live records without dropping or duplicating any owner. -/
theorem migrate_result (w : α → Nat) (src : Slots α) (offer : Option Nat) (target : Nat → α → Nat) :
    match migrate src offer target with
    | .refused old => old = src
    | .moved dest => held w dest = held w src := by
  cases offer with
  | none => rfl
  | some n =>
    cases h : scatter target 0 src (List.replicate n none) with
    | none => simp [migrate, h]
    | some dest =>
      have vacant : held w (List.replicate n none) = 0 := by
        induction n with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ, held, cellMass]
      simpa [migrate, h, vacant] using scatter_balance w target 0 src _ dest h

theorem migrated_drop_exact [BEq τ] [LawfulBEq τ] (release : α → List τ) (token : τ)
    {src dest : Slots α} {offer : Option Nat} {target : Nat → α → Nat}
    (ok : migrate src offer target = .moved dest) :
    (dispose release dest).2.count token = (dispose release src).2.count token := by
  have transferred := migrate_result (fun x => (release x).count token) src offer target
  rw [ok] at transferred
  simpa only [dispose_exact] using transferred

private def placementExample : Option (List Nat × List Nat) := do
  let owners := fun row : Nat × Nat => [row.1, row.2]
  let src := [none, some (11, 12), none, some (21, 22)]
  let .refused kept := migrate src (some 2) (fun _ _ => 0) | none
  let .moved dest := migrate kept (some 3) (fun _ row => if row.1 = 11 then 2 else 0) | none
  let (rest, some x) := take dest 0 | none
  return (owners x, (dispose owners rest).2)

example : placementExample = some ([21, 22], [11, 12]) := by decide

end Vive.OwnedSlots
