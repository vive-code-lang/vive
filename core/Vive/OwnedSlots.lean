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

private theorem read_cut (p t : Slots α) (v : Option α) :
    (p ++ v :: t)[p.length]? = some v := by
  induction p with
  | nil => simp
  | cons head p ih => simp [List.cons_append, ih]

private theorem write_cut (p t : Slots α) (v w : Option α) :
    (p ++ v :: t).set p.length w = p ++ w :: t := by
  induction p with
  | nil => simp
  | cons head p ih => simp [List.cons_append, ih]

private theorem write_second (pre mid t : Slots α) (v : α) :
    (pre ++ none :: (mid ++ none :: t)).set (pre.length + 1 + mid.length) (some v) =
      pre ++ none :: (mid ++ some v :: t) := by
  induction pre with
  | cons a pre ih =>
    simpa only [List.length_cons, List.cons_append, Nat.succ_add, List.set_cons_succ] using
      congrArg (a :: ·) ih
  | nil =>
    simp only [List.length_nil, Nat.zero_add, List.nil_append, Nat.one_add,
      List.set_cons_succ, List.cons.injEq, true_and]
    induction mid with
    | nil => rfl
    | cons a mid ih =>
      simpa only [List.length_cons, List.cons_append, List.set_cons_succ, List.cons.injEq, true_and] using ih

private theorem cross_holes (pre mid tail : Slots α) (x : Option α) :
    (relocate (pre ++ x :: (mid ++ none :: tail)) pre.length (pre.length + 1 + mid.length)).2 =
      pre ++ none :: (mid ++ x :: tail) := by
  have hs := read_cut pre (mid ++ none :: tail) x
  have ht : (pre ++ x :: (mid ++ none :: tail))[pre.length + 1 + mid.length]? = some none := by
    have idx : (pre ++ [x] ++ mid).length = pre.length + 1 + mid.length := by simp; omega
    rw [← idx]
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      read_cut (pre ++ [x] ++ mid) tail none
  cases x with
  | none =>
    unfold relocate
    rw [hs, ht]
    rfl
  | some v =>
    unfold relocate
    rw [hs, ht]
    change ((pre ++ some v :: (mid ++ none :: tail)).set pre.length none).set
      (pre.length + 1 + mid.length) (some v) = _
    rw [write_cut]
    exact write_second pre mid tail v

/-- Execute the descending loop, including moves from vacant sources. -/
def shiftRight (s : Slots α) (cut width : Nat) : Nat → Slots α
  | 0 => s
  | count + 1 =>
    let i := cut + count
    shiftRight (relocate s i (i + width)).2 cut width count

/-- The checked loop shifts its entire sparse block across a positive run
    of vacant slots. Cells outside the block and its vacancies are untouched. -/
theorem shiftRight_block (pre block tail : Slots α) (width : Nat) :
    shiftRight (pre ++ block ++ List.replicate (width + 1) none ++ tail)
        pre.length (width + 1) block.length =
      pre ++ List.replicate (width + 1) none ++ block ++ tail := by
  suffices h : ∀ (rev rest : Slots α),
      shiftRight (pre ++ rev.reverse ++ List.replicate (width + 1) none ++ rest)
          pre.length (width + 1) rev.length =
        pre ++ List.replicate (width + 1) none ++ rev.reverse ++ rest by
    simpa using h block.reverse tail
  intro rev
  induction rev with
  | nil => intro tail; simp [shiftRight]
  | cons x xs ih =>
    intro tail
    simp only [List.reverse_cons, List.length_cons, shiftRight]
    have step := cross_holes (pre ++ xs.reverse) (List.replicate width none) tail x
    rw [List.length_append, List.length_reverse, List.length_replicate] at step
    have gap : List.replicate (width + 1) (none : Option α) ++ tail =
        List.replicate width none ++ none :: tail := by rw [List.replicate_succ']; simp
    have idx : pre.length + xs.length + (width + 1) = pre.length + xs.length + 1 + width := by omega
    simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at step ⊢
    rw [gap, idx, step]
    simpa only [List.replicate_succ, List.append_assoc, List.cons_append, List.nil_append] using ih (x :: tail)

/-- The descending source loop on newly reserved slots implements an insertion
    of vacancies without duplicating or dropping any resident element. -/
theorem shiftRight_openGap (s : Slots α) (cut width : Nat) (valid : cut ≤ s.length) :
    shiftRight (s ++ List.replicate (width + 1) none) cut (width + 1) (s.length - cut) =
      openGap s cut (width + 1) := by
  have h := shiftRight_block (s.take cut) (s.drop cut) [] width
  simpa [List.length_take, Nat.min_eq_left valid, List.take_append_drop, openGap] using h

/-- A successful growth bounds every destination below the new capacity,
    so adding the gap width to a source index cannot wrap a machine word. -/
theorem shiftRight_target_lt (i old count : Nat) (inside : i < old) (growing : old < count) :
    i + (count - old) < count := by omega

/-- Move a disjoint segment in forward order. Each relocation transfers an
    occupied cell or leaves a vacant source unchanged. -/
def moveForward (s : Slots α) (start width : Nat) : Nat → Slots α
  | 0 => s
  | count + 1 =>
    moveForward (relocate s start (start + width)).2 (start + 1) width count

theorem moveForward_disjoint (pre block between tail : Slots α) :
    moveForward (pre ++ block ++ between ++ List.replicate block.length none ++ tail)
        pre.length (block.length + between.length) block.length =
      pre ++ List.replicate block.length none ++ between ++ block ++ tail := by
  induction block generalizing pre between with
  | nil => simp [moveForward]
  | cons x xs ih =>
    simp only [List.length_cons, moveForward]
    have step := cross_holes pre (xs ++ between) (List.replicate xs.length none ++ tail) x
    have input : pre ++ (x :: xs) ++ between ++ List.replicate (xs.length + 1) none ++ tail =
        pre ++ x :: ((xs ++ between) ++ none :: (List.replicate xs.length none ++ tail)) := by
      simp [List.replicate_succ, List.append_assoc]
    have dest : pre.length + (xs.length + 1 + between.length) =
        pre.length + 1 + (xs ++ between).length := by simp; omega
    rw [input, dest, step]
    have widths : xs.length + 1 + between.length = xs.length + (between ++ [x]).length := by simp; omega
    rw [widths]
    have rest := ih (List.append pre ([none] : Slots α)) (List.append between [x])
    simpa [Slots, List.append_assoc, List.replicate_succ] using rest

/-- Moving a full ring's prefix to the fresh half leaves suffix and prefix
    adjacent in logical order from the original head. -/
theorem growRingPrefix (front back : Slots α) :
    let cap := front.length + back.length
    let grown := moveForward ((front ++ back) ++ List.replicate cap none) 0 cap front.length
    (grown.drop front.length).take cap = back ++ front := by
  dsimp only
  have moved : moveForward ((front ++ back) ++ List.replicate (front.length + back.length) none)
      0 (front.length + back.length) front.length =
      List.replicate front.length none ++ back ++ front ++ List.replicate back.length none := by
    simpa only [List.length_nil, List.nil_append, List.append_assoc, List.replicate_append_replicate] using
      moveForward_disjoint ([] : Slots α) front back (List.replicate back.length none)
  rw [moved]
  have span : (back ++ front).length = front.length + back.length := by simp [Nat.add_comm]
  rw [← span]
  simp [List.append_assoc]
  rw [← List.append_assoc, ← List.length_append, List.take_left]

/-- Moving the suffix to the end of the fresh half restores the old order
    across the new wrap point. -/
theorem growRingSuffix (front back : Slots α) :
    let cap := front.length + back.length
    let grown := moveForward ((front ++ back) ++ List.replicate cap none) front.length cap back.length
    grown.drop (cap + front.length) ++ grown.take front.length = back ++ front := by
  dsimp only
  have moved : moveForward ((front ++ back) ++ List.replicate (front.length + back.length) none)
      front.length (front.length + back.length) back.length =
      front ++ List.replicate (front.length + back.length) none ++ back := by
    simpa only [List.append_nil, List.append_assoc, List.length_replicate, List.replicate_append_replicate,
      Nat.add_comm back.length front.length] using
      moveForward_disjoint front back (List.replicate front.length none) ([] : Slots α)
  rw [moved]
  simp [List.append_assoc, Nat.add_comm (front.length + back.length) front.length]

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

/-- The relocated resident changes the bank at its original position,
    so the move crossed the success edge. -/
private theorem cross_live (pre mid tail : Slots α) (x : α) :
    (relocate (pre ++ some x :: (mid ++ none :: tail)) pre.length
      (pre.length + 1 + mid.length)).1 = true := by
  have source := read_cut pre (mid ++ none :: tail) (some x)
  have target : (pre ++ some x :: (mid ++ none :: tail))[pre.length + 1 + mid.length]? = some none := by
    have pos : (pre ++ [some x] ++ mid).length = pre.length + 1 + mid.length := by simp; omega
    rw [← pos]
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      read_cut (pre ++ [some x] ++ mid) tail none
  simp [relocate, movable, source, target]

/-- Read a physical bank from its new logical origin. -/
private def fromHead (s : Slots α) (head : Nat) : Slots α :=
  s.drop head ++ s.take head

theorem rotateFull (before after : Slots α) :
    fromHead (before ++ after) before.length = after ++ before := by
  simp [fromHead]

/-- Moving the origin before looking up another offset composes modulo capacity. -/
theorem rotateOrigin (head step offset cap : Nat) :
    ((head + step) % cap + offset) % cap = (head + (step + offset)) % cap := by
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Express the physical bank from its old head. A left step relocates its
    first item to the first vacancy, then advances the origin by one. -/
theorem rotateSpareLeft (x : α) (rest holes : Slots α) :
    let bank := some x :: (rest ++ none :: holes)
    let moved := relocate bank 0 (1 + rest.length)
    moved.1 = true ∧ fromHead moved.2 1 = rest ++ some x :: (holes ++ [none]) := by
  dsimp only
  refine ⟨by simpa using cross_live ([] : Slots α) rest holes x, ?_⟩
  have step := cross_holes ([] : Slots α) rest holes (some x)
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at step
  rw [step]
  simp [fromHead, List.append_assoc]

/-- A right step puts the last live item into the vacancy immediately before
    the old head. Reading from that cell yields the old last item first. -/
theorem rotateSpareRight (x : α) (rest holes : Slots α) :
    let bank := rest ++ some x :: (holes ++ [none])
    let dst := rest.length + 1 + holes.length
    let moved := relocate bank rest.length dst
    moved.1 = true ∧ fromHead moved.2 dst = some x :: (rest ++ none :: holes) := by
  dsimp only
  refine ⟨by simpa using cross_live rest holes [] x, ?_⟩
  have step := cross_holes rest holes [] (some x)
  simp only [List.nil_append] at step
  rw [step]
  have pos : (rest ++ none :: holes).length = rest.length + 1 + holes.length := by
    simp; omega
  have input : rest ++ none :: (holes ++ [some x]) = (rest ++ none :: holes) ++ [some x] := by
    simp [List.append_assoc]
  rw [input, ← pos]
  exact rotateFull (rest ++ none :: holes) [some x]

/-- When a valid consuming iterator has residents left, scanning its unvisited
    suffix reaches an occupied slot before the end of the allocation. -/
theorem nextOccupied (region : Slots α) (nonempty : region.filterMap id ≠ []) :
    ∃ i x, i < region.length ∧ region[i]? = some (some x) := by
  induction region with
  | nil => simp at nonempty
  | cons v tail ih =>
    cases v with
    | none =>
      obtain ⟨i, x, bound, found⟩ := ih (by simpa using nonempty)
      exact ⟨i + 1, x, by simp; omega, by simpa using found⟩
    | some x => exact ⟨0, x, by simp, by simp⟩

/-- Consume at most the next `count` physical slots. Vacancies yield no item;
    a successful take returns the original resident and leaves a vacancy. -/
def consumeSlots (s : Slots α) (pos : Nat) : Nat → List α × Slots α
  | 0 => ([], s)
  | n + 1 =>
    let (after, value) := take s pos
    let (later, final) := consumeSlots after (pos + 1) n
    (value.toList ++ later, final)

/-- Arbitrary residents are yielded once in physical order. Every visited
    slot becomes vacant; neither unvisited region changes. -/
theorem consumeSlots_range (before region after : Slots α) :
    consumeSlots (before ++ region ++ after) before.length region.length =
      (region.filterMap id, before ++ List.replicate region.length none ++ after) := by
  induction region generalizing before with
  | nil => simp [consumeSlots]
  | cons x xs ih =>
    have read := read_cut before (xs ++ after) x
    have written := write_cut before (xs ++ after) x none
    have rest := ih (before ++ [none])
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append] at rest
    cases x with
    | none =>
      simp only [List.cons_append, List.length_cons, consumeSlots, take, read,
        Option.toList_none, List.nil_append, List.filterMap_cons, id_eq,
        List.replicate_succ, List.append_assoc]
      exact rest
    | some v =>
      simp only [List.cons_append, List.length_cons, consumeSlots, take, read,
        written, Option.toList_some, List.singleton_append, List.filterMap_cons,
        id_eq, List.replicate_succ, List.append_assoc]
      simp [rest]

end Vive.OwnedSlots
