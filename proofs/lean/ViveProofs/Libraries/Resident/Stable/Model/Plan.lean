-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Model.Sequence

namespace ViveProofs.Libraries.Resident.Stable

open IndexedSort

abbrev IndexMap := Nat → Nat

/-- A destination-to-source map. Injectivity within this finite range
    ensures that every source has exactly one destination. -/
structure Plan (n : Nat) (src : IndexMap) : Prop where
  bound : ∀ i, i < n → src i < n
  unique : ∀ i j, i < n → j < n → src i = src j → i = j

def reset (src : IndexMap) (i : Nat) (j : Nat) := if j = i then i else src j

def Fixed (src : IndexMap) (k : Nat) := ∀ i, i < k → src i = i

theorem Fixed.reset (fixed : Fixed src k) (i : Nat) : Fixed (Stable.reset src i) k := by
  intro j low
  by_cases same : j = i <;> simp [Stable.reset,same,fixed j low]

structure Realizes (goal : Sequence α) (n : Nat) (src : IndexMap) (values : Sequence α) extends Plan n src where
  residents : ∀ i, i < n → values (src i) = goal i

theorem Plan.start (h : Plan n src) (values : Sequence α) : Realizes (values ∘ src) n src values :=
  ⟨h,fun _ _ => rfl⟩

theorem Realizes.rename (h : Realizes goal n src values) (eq : ∀ i, i < n → dst i = src i) :
    Realizes goal n dst values := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i low; rw [eq i low]; exact h.bound i low
  · intro i j a b same
    rw [eq i a,eq j b] at same
    exact h.unique i j a b same
  · intro i low; rw [eq i low]; exact h.residents i low

theorem Realizes.transpose (h : Realizes goal n src values) (left : i < n) (right : j < n)
    (reindex : ∀ a, a < n → dst a = exchange i j (src a)) :
    Realizes goal n dst (swap values i j) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a low
    rw [reindex a low]
    exact exchange_inside left right (h.bound a low)
  · intro x y a b eq
    rw [reindex x a,reindex y b] at eq
    have pre := congrArg (exchange i j) eq
    rw [exchange_twice,exchange_twice] at pre
    exact h.unique x y a b pre
  · intro a low
    simpa [swap,reindex a low] using h.residents a low

/-- Following an unfinished cycle carries the first resident at the
    cursor. The first destination itself is already fixed after the
    first exchange. -/
def locate (src : IndexMap) (first cursor j : Nat) :=
  if j ≠ first ∧ src j = first then cursor else src j

theorem locate_start (src : IndexMap) (i : Nat) : locate src i i = src := by
  funext j
  unfold locate
  split
  · rename_i h; exact h.2.symm
  · rfl

structure Cycle (goal : Sequence α) (n first cursor : Nat) (src : IndexMap) (values : Sequence α) : Prop where
  first_ : first < n
  active : cursor < n
  prefix_ : Fixed src first
  carried : first ≠ cursor → src first = first
  missing : first ≠ cursor → ∀ i, i < n → src i ≠ cursor
  current : Realizes goal n (locate src first cursor) values

namespace Cycle

theorem start (h : Realizes goal n src values) (inside : first < n) (fixed : Fixed src first) :
    Cycle goal n first first src values :=
  ⟨inside,inside,fixed,by simp,by simp,by rwa [locate_start]⟩

variable {α : Type} {goal values : Sequence α} {n first cursor : Nat} {src : IndexMap}
  (h : Cycle goal n first cursor src values)

include h in
theorem next_bound : src cursor < n := by
  by_cases last : src cursor = first
  · rw [last]; exact h.first_
  · simpa [locate,last] using h.current.bound cursor h.active

include h in
theorem changes (continue_ : src cursor ≠ first) : src cursor ≠ cursor := by
  by_cases initial : first = cursor
  · exact initial ▸ continue_
  · exact h.missing initial _ h.active

include h in
private theorem unique (continue_ : src cursor ≠ first) (hit : i < n) (eq : src i = src cursor) : i = cursor :=
  h.current.unique i cursor hit h.active (by simp [locate,eq,continue_])

include h in
private theorem reindex (go : src cursor ≠ first) (inside : i < n) :
    locate (reset src cursor) first (src cursor) i = exchange cursor (src cursor) (locate src first cursor i) := by
  by_cases here : i = cursor
  · subst i
    simp [locate,reset,go]
  by_cases redirect : i ≠ first ∧ src i = first
  · simp [locate,reset,here,redirect.1,redirect.2]
  have notNext : src i ≠ src cursor := fun e => here (h.unique go inside e)
  have notHere : src i ≠ cursor := by
    by_cases initial : first = cursor
    · subst first
      exact fun e => redirect ⟨here,e⟩
    · exact h.missing initial i inside
  simp [locate,reset,here,redirect,notNext,notHere]

include h in
theorem advance (go : src cursor ≠ first) :
    Cycle goal n first (src cursor) (reset src cursor) (swap values cursor (src cursor)) := by
  refine ⟨h.first_,h.next_bound,h.prefix_.reset _,?_,?_,?_⟩
  · intro _
    by_cases start_ : first = cursor
    · simp [reset,start_]
    · simp [reset,start_,h.carried start_]
  · intro _ i low
    by_cases here : i = cursor
    · simp [reset,here,Ne.symm (h.changes go)]
    · simpa [reset,here] using (show src i ≠ src cursor from fun eq => here (h.unique go low eq))
  · exact h.current.transpose h.active h.next_bound (fun _ a => h.reindex go a)

include h in
theorem close (end_ : src cursor = first) :
    Realizes goal n (reset src cursor) values ∧ Fixed (reset src cursor) (first+1) := by
  have routed : locate src first cursor cursor = cursor := by
    by_cases same : cursor = first
    · simp [locate,end_,←same]
    · simp [locate,same,end_]
  constructor
  · apply h.current.rename
    intro i low
    by_cases current : i = cursor
    · subst i; simp [reset,routed]
    have clear : ¬(i ≠ first ∧ src i = first) := by
      rintro ⟨diff,points⟩
      have eq : locate src first cursor i = locate src first cursor cursor := by rw [routed]; simp [locate,diff,points]
      exact current (h.current.unique i cursor low h.active eq)
    simp [reset,locate,current,clear]
  · intro i low
    by_cases eq : i = first
    · subst i
      by_cases start_ : first = cursor
      · simp [reset,start_]
      · simp [reset,start_,h.carried start_]
    · exact (h.prefix_.reset cursor) i (by omega)

end Cycle

end ViveProofs.Libraries.Resident.Stable
