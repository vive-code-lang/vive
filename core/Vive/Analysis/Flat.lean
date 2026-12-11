-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Propagation
import Vive.Analysis.Flow.Graph

/-! Forward inference of an optional fact. At each PC the flat domain
    progresses from unreached to a known fact to reached with no fact.
    Distinct incoming facts have no common information. -/

namespace Vive.Analysis.Flat

abbrev Table (α : Type) := Array (Option (Option α))
abbrev AtPC (α : Type) := Nat → Option (Option α)
abbrev Transfer (α ι : Type) := Nat → Option α → ι → List (Nat × Option α)

variable {α ι : Type} {step : Transfer α ι} {code : Array ι}

def lookup (a : Table α) (pc : Nat) := (a[pc]?).join

/-- A target may keep the incoming fact or forget it. -/
def Fits (x y : Option α) := y = none ∨ y = x

theorem Fits.trans (h : Fits x y) (k : Fits y z) : Fits x z := by
  rcases k with nil | rfl
  · exact .inl nil
  exact h

def Accepts (table : AtPC α) (pc : Nat) (incoming : Option α) :=
  ∃ stored, table pc = some stored ∧ Fits incoming stored

theorem Accepts.of_fits (hit : Accepts table pc y) (fit : Fits x y) : Accepts table pc x := by
  obtain ⟨z, hz, less⟩ := hit
  exact ⟨z, hz, fit.trans less⟩

def edges (step : Transfer α ι) (code : Array ι) (pc : Nat) (f : Option α) :=
  match code[pc]? with
  | some ins => step pc f ins
  | none => []

structure Solution (step : Transfer α ι) (code : Array ι) (atPC : AtPC α) : Prop where
  entry : 0 < code.size → Accepts atPC 0 none
  next : ∀ pc f, atPC pc = some f → ∀ k t, (k,t) ∈ edges step code pc f →
    k < code.size ∧ Accepts atPC k t

def Finer (size : Nat) (a b : AtPC α) :=
  ∀ pc < size, ∀ t, a pc = some t → Accepts b pc t

def Principal (step : Transfer α ι) (code : Array ι) (a : AtPC α) :=
  Solution step code a ∧ ∀ b, Solution step code b → Finer code.size a b

def Monotone (step : Transfer α ι) :=
  ∀ pc x ins k out, (k,out) ∈ step pc x ins →
    ∀ y, Fits x y → ∃ t, (k,t) ∈ step pc y ins ∧ Fits out t

private def below : Option (Option α) → Option (Option α) → Prop
  | none, _ => True
  | some x, some y => Fits x y
  | some _, none => False

private def rank : Option (Option α) → Nat
  | none => 2
  | some (some _) => 1
  | some none => 0

private theorem refl (x : Option (Option α)) : below x x := by cases x <;> simp [below, Fits]

private def merge [DecidableEq α] (a b : Option (Option α)) : Merge below a b :=
  match a,b with
  | none,y => .ok y trivial (refl y) (fun _ _ r => r)
  | some x,none => .ok (some x) (refl _) trivial (fun _ l _ => l)
  | some x,some y =>
    if eq : x = y then .ok (some x) (refl _) (by subst y; exact refl _) (fun _ l _ => l)
    else .ok (some none) (.inl rfl) (.inl rfl) (by
      intro z a b
      cases z with
      | none => contradiction
      | some u => rcases a with rfl | rfl <;> simp_all [below, Fits])

def domain (α : Type) [DecidableEq α] : Domain (Option (Option α)) where
  le := below
  refl := refl
  trans := by
    intro x y z h k
    cases x <;> cases y <;> cases z <;> first | trivial | contradiction | exact Fits.trans h k
  rank := rank
  growth := by
    intro x y h
    cases x with
    | none => cases y with
      | none => exact .inl rfl
      | some v => cases v <;> right <;> simp [rank]
    | some x => cases y with
      | none => contradiction
      | some y => rcases h with rfl | rfl
                  · cases x <;> simp [rank]
                  · exact .inl rfl
  merge := merge

def rules [DecidableEq α] (step : Transfer α ι) : Propagation.Rules (Option α) ι Unit where
  domain := domain α
  initial := none
  edge := fun pc x ins k y => (k,y) ∈ step pc x ins
  demands := step
  demands_iff := fun _ _ _ _ _ => Iff.rfl
  conflict := fun _ => ()
  missing := fun _ => ()

/-- The solver returns a table when the entry exists and every target
    reached by the inferred facts belongs to the allocated graph. -/
def solve [DecidableEq α] (step : Transfer α ι) (code : Array ι) : Option (Table α) :=
  if 0 < code.size then
    match Propagation.infer (rules step) code with
    | .found table _ => some table
    | .failed _ _ => none
  else none

private theorem solve_iff [DecidableEq α] :
    solve step code = some a ↔ 0 < code.size ∧ Propagation.Inferred (rules step) code a := by
  unfold solve
  split <;> rename_i nonempty
  · cases Propagation.infer (rules step) code with
    | found b hb =>
      exact ⟨fun eq => ⟨nonempty, Option.some.inj eq ▸ hb⟩, fun h => congrArg some (hb.unique h.2)⟩
    | failed _ no => exact ⟨by intro h; contradiction, fun h => (no a h.2).elim⟩
  · simp [nonempty]

private theorem lookup_iff : lookup a i = some f ↔ a[i]? = some (some f) := by
  unfold lookup
  cases a[i]? <;> simp

private theorem includes_iff [DecidableEq α] :
    Propagation.Includes (rules step) a (i,f) ↔ Accepts (lookup a) i f := by
  constructor
  · rintro ⟨v, hv, less⟩
    cases v with
    | none => contradiction
    | some x => exact ⟨x, lookup_iff.mpr hv, less⟩
  rintro ⟨v, hv, less⟩
  exact ⟨some v, lookup_iff.mp hv, less⟩

theorem solve_solution [DecidableEq α] (run : solve step code = some a) :
    0 < code.size ∧ a.size = code.size ∧ Solution step code (lookup a) := by
  obtain ⟨nonempty, path⟩ := solve_iff.mp run
  obtain ⟨init, closed⟩ := path.closed
  have length : a.size = code.size := by
    simpa [Propagation.start] using ((Domain.arrays_iff _).mp init).1.symm
  refine ⟨nonempty, length, fun _ => ?_, ?_⟩
  · apply includes_iff.mp (Propagation.at_index init (x := some none) ?_)
    simp [Propagation.start, rules, nonempty]
  intro pc f here k t edge
  unfold edges at edge
  split at edge <;> try contradiction
  rename_i ins fetch
  have next := closed pc f ins (lookup_iff.mp here) fetch k t edge
  obtain ⟨_, hit, _⟩ := next
  exact ⟨length ▸ (Array.getElem?_eq_some_iff.mp hit).1, includes_iff.mp (closed _ _ _ (lookup_iff.mp here) fetch _ _ edge)⟩

private def rows (n : Nat) (a : AtPC α) : Table α := Array.ofFn fun i : Fin n => a i

private theorem rows_accept [DecidableEq α] (hi : i < n) :
    Propagation.Includes (rules step) (rows n a) (i,f) ↔ Accepts a i f := by
  simp [includes_iff, Accepts, lookup, rows, hi]

private theorem start_below [DecidableEq α] (sol : Solution step code atPC) :
    (Propagation.tables (rules step)).le (Propagation.start (rules step) code) (rows code.size atPC) := by
  refine (Domain.arrays_iff _).mpr ⟨by simp [Propagation.start, rows], ?_⟩
  intro pc x y initial target
  have hi : pc < code.size := by simpa [rows] using (Array.getElem?_eq_some_iff.mp target).1
  by_cases first : pc = 0
  · subst pc
    simp [Propagation.start, rules, hi] at initial
    obtain ⟨v, hv, fit⟩ := (rows_accept (step := step) hi).mpr (sol.entry hi)
    cases Option.some.inj (hv.symm.trans target)
    rw [← initial]
    exact fit
  have nil : x = none := by
    simpa [Propagation.start, Array.getElem?_setIfInBounds, hi, Ne.symm first] using initial.symm
  rw [nil]
  trivial

/-- The solver can find a table whenever *any* assignment satisfies the
    constraints. Its result is finer than that assignment at every PC. -/
theorem solve_finer [DecidableEq α] (mono : Monotone step) (sol : Solution step code atPC)
    (nonempty : 0 < code.size) :
    ∃ a, solve step code = some a ∧ Finer code.size (lookup a) atPC := by
  obtain ⟨t, path, smaller⟩ := Propagation.within (code := code) (start_below sol) (by
    intro a le pc f ins known fetch k out edge
    have hi := (Array.getElem?_eq_some_iff.mp fetch).1
    obtain ⟨y, hy, fit⟩ := (rows_accept hi).mp (Propagation.at_index le known)
    obtain ⟨z, next, covered⟩ := mono _ _ _ _ _ edge _ fit
    obtain ⟨inside, final⟩ := sol.next _ y hy k z (by simpa [edges, fetch] using next)
    exact (rows_accept inside).mpr (final.of_fits covered))
  exact ⟨t, solve_iff.mpr ⟨nonempty, path⟩, fun i hi _ hit =>
    (rows_accept hi).mp (Propagation.at_index smaller (lookup_iff.mp hit))⟩

theorem principal [DecidableEq α] (mono : Monotone step) (run : solve step code = some a) :
    Principal step code (lookup a) := by
  obtain ⟨first, _, solution⟩ := solve_solution run
  refine ⟨solution, ?_⟩
  intro b sol
  obtain ⟨t, done, less⟩ := solve_finer mono sol first
  cases Option.some.inj (run.symm.trans done)
  exact less

theorem Principal.unique (a : Principal step code x) (b : Principal step code y) (hi : i < code.size) :
    x i = y i := by
  cases hx : x i with
  | none =>
    cases hy : y i with
    | none => rfl
    | some f => obtain ⟨_, e, _⟩ := b.2 _ a.1 _ hi _ hy; rw [hx] at e; contradiction
  | some f =>
    obtain ⟨g, hy, fit⟩ := a.2 _ b.1 _ hi _ hx
    obtain ⟨_, e, back⟩ := b.2 _ a.1 _ hi _ hy
    cases Option.some.inj (hx.symm.trans e)
    rw [hy]
    rcases fit with rfl | rfl <;> simp_all [Fits]

/-- Every finite visit is accounted for by the table returned by the
    executable solver, for a meaning preserved by transfer and forgetting. -/
theorem facts_on_visit [DecidableEq α] {meaning : Option α → σ → Prop}
    (run : solve step code = some table) (forget : ∀ x, meaning none x)
    (edgeOK : ∀ {pc f x dst y}, meaning f x → move pc x dst y →
      ∃ out, (dst,out) ∈ edges step code pc f ∧ meaning out y)
    (visit : Visit move initial pc x) :
    ∃ f, lookup table pc = some f ∧ meaning f x := by
  obtain ⟨nonempty, _, sol⟩ := solve_solution run
  have recover : ∀ {k out x}, Accepts (lookup table) k out → meaning out x →
      ∃ f, lookup table k = some f ∧ meaning f x := by
    rintro _ _ _ ⟨f, hit, less⟩ valid
    exact ⟨f, hit, less.elim (fun eq => eq.symm ▸ forget _) (fun eq => eq.symm ▸ valid)⟩
  induction visit with
  | entry => exact recover (sol.entry nonempty) (forget _)
  | next _ move ih =>
    obtain ⟨f, hit, good⟩ := ih
    obtain ⟨out, edge, valid⟩ := edgeOK good move
    exact recover (sol.next _ _ hit _ _ edge).2 valid

/-- If no instruction creates a fact from the empty fact, no reached
    instruction can have a fact in the principal solution. -/
theorem Principal.unseeded (best : Principal step code a)
    (preserves : ∀ pc k t, (k,t) ∈ edges step code pc none → t = none)
    (hi : i < code.size) (hit : a i = some f) : f = none := by
  classical
  let keep := fun pc => if a pc = some none then some (none : Option α) else none
  have kept {pc} (h : Accepts a pc none) : Accepts keep pc none := by
    obtain ⟨u, hu, rfl | rfl⟩ := h <;> exact ⟨none, by simp [keep, hu], .inl rfl⟩
  have sol : Solution step code keep := by
    refine ⟨fun live => kept (best.1.entry live), ?_⟩
    intro pc x hx k t edge
    unfold keep at hx
    split at hx <;> try contradiction
    rename_i seen
    cases hx
    cases preserves pc k t edge
    obtain ⟨bound, old⟩ := best.1.next pc none seen k none edge
    exact ⟨bound, kept old⟩
  obtain ⟨_, h, _⟩ := best.2 _ sol i hi f hit
  unfold keep at h
  split at h <;> try contradiction
  simpa [hit] using ‹a i = some none›

end Vive.Analysis.Flat
