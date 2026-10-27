import Lean.Elab.Tactic.Omega

namespace Vive.Std.BTreeBounds

/-- Entries [0,lo) are on the left of the cut, entries [hi,n) are on
    the right. The source chooses which side receives equality. -/
structure Cut (left : Nat → Prop) (n lo hi : Nat) : Prop where
  limits : lo ≤ hi ∧ hi ≤ n
  before : ∀ i, i < lo → left i
  after : ∀ i, hi ≤ i → i < n → ¬ left i

theorem start (left : Nat → Prop) (n : Nat) : Cut left n 0 n :=
  ⟨by omega,fun _ h => by omega,fun _ h k => by omega⟩

theorem midpoint (lo hi : UInt64) (openInterval : lo < hi) (count : hi.toNat ≤ 9) :
    let m := (lo+hi) >>> 1
    m.toNat = (lo.toNat+hi.toNat)/2 ∧ lo.toNat ≤ m.toNat ∧ m.toNat < hi.toNat ∧
      m.toNat-lo.toNat < hi.toNat-lo.toNat ∧ hi.toNat-(m.toNat+1) < hi.toNat-lo.toNat := by
  dsimp only
  have interval := UInt64.lt_iff_toNat_lt.mp openInterval
  rw [UInt64.toNat_shiftRight, UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  simp only [Nat.shiftRight_eq_div_pow]
  rw [show 2^(UInt64.toNat 1 % 64) = 2 by decide]
  omega

private def MonotoneLeft (p : Nat → Prop) (n : Nat) :=
  ∀ i j, i ≤ j → j < n → p j → p i

theorem sorted_left (key : Nat → Nat) (n q : Nat) (equalLeft : Bool)
    (ordered : ∀ i j, i ≤ j → j < n → key i ≤ key j) :
    MonotoneLeft (fun i => if equalLeft then key i ≤ q else key i < q) n := by
  intro i j le inside atJ
  have order := ordered i j le inside
  cases equalLeft with
  | false => exact Nat.lt_of_le_of_lt order atJ
  | true => exact Nat.le_trans order atJ

theorem advance (cut : Cut left n lo hi) (order : MonotoneLeft left n)
    (within : lo ≤ m ∧ m < hi) (yes : left m) : Cut left n (m+1) hi := by
  refine ⟨by have := cut.limits; omega,?_,cut.after⟩
  intro i inside
  exact order i m (by omega) (by have := cut.limits; omega) yes

theorem retreat (cut : Cut left n lo hi) (order : MonotoneLeft left n)
    (within : lo ≤ m ∧ m < hi) (no : ¬ left m) : Cut left n lo m := by
  refine ⟨by have := cut.limits; omega,cut.before,?_⟩
  intro i after valid yes
  exact no (order m i after valid yes)

theorem endpoints (cut : Cut left n pos pos) :
    (pos < n → ¬ left pos) ∧ (0 < pos → left (pos-1)) ∧
    (∀ i, i < n → ¬ left i → pos ≤ i) ∧ (∀ i, i < n → left i → i < pos) := by
  refine ⟨fun inside => cut.after pos (by omega) inside,fun positive => cut.before _ (by omega),?_,?_⟩
  · intro i _ no
    by_cases h : i < pos
    · exact False.elim (no (cut.before i h))
    · omega
  · intro i valid yes
    by_cases h : pos ≤ i
    · exact False.elim (cut.after i h valid yes)
    · omega

/-- The linear loop keeps every examined position on the left of the cut. -/
theorem linear_step (cut : Cut left n pos n) (order : MonotoneLeft left n)
    (inside : pos < n) (yes : left pos) : Cut left n (pos+1) n :=
  advance cut order ⟨Nat.le_refl pos, inside⟩ yes

theorem linear_stop (cut : Cut left n pos n) (order : MonotoneLeft left n)
    (no : ¬ left pos) : Cut left n pos pos := by
  refine ⟨⟨Nat.le_refl pos, cut.limits.1⟩, cut.before, ?_⟩
  intro i after valid yes
  exact no (order pos i after valid yes)

/-- Node keys are unique. At equality a strict forward search descends
    just after the matching position, a strict reverse search just before it. -/
theorem strict_equal (key : Nat → Nat) (n pos q : Nat)
    (sorted : ∀ i j, i < j → j < n → key i < key j)
    (inside : pos < n) (equal : key pos = q) :
    Cut (fun i => key i ≤ q) n (pos+1) (pos+1) ∧
      Cut (fun i => key i < q) n pos pos := by
  constructor
  · refine ⟨by omega, ?_, ?_⟩
    · intro i hi
      by_cases same : i = pos
      · simp [same, equal]
      · exact Nat.le_of_lt (equal ▸ sorted i pos (by omega) inside)
    · intro i after valid le
      have greater := sorted pos i (by omega) valid
      omega
  · refine ⟨by omega, ?_, ?_⟩
    · intro i before
      exact equal ▸ sorted i pos before inside
    · intro i after valid less
      by_cases same : i = pos
      · simp [same, equal] at less
      · have greater := sorted pos i (by omega) valid
        omega

/-- `precedes` can use increasing or decreasing key order. The selected
    child lies between the query and the ancestor's candidate. -/
def Best (precedes : Nat → Nat → Prop) (eligible members : Nat → Prop) (x : Nat) : Prop :=
  members x ∧ eligible x ∧ ∀ y, members y → eligible y → precedes x y

theorem child_improves (transitive : ∀ {x y z}, precedes x y → precedes y z → precedes x z)
    (parent : Best precedes eligible rest a) (child : Best precedes eligible subtree b)
    (closer : precedes b a) : Best precedes eligible (fun y => subtree y ∨ rest y) b := by
  refine ⟨Or.inl child.1,child.2.1,?_⟩
  intro y membership ok
  rcases membership with below | other
  · exact child.2.2 y below ok
  · exact transitive closer (parent.2.2 y other ok)

theorem child_empty {subtree : Nat → Prop} (parent : Best precedes eligible rest a)
    (empty : ∀ y, subtree y → ¬ eligible y) :
    Best precedes eligible (fun y => subtree y ∨ rest y) a := by
  refine ⟨Or.inr parent.1,parent.2.1,?_⟩
  intro y membership ok
  rcases membership with below | other
  · exact False.elim (empty y below ok)
  · exact parent.2.2 y other ok

end Vive.Std.BTreeBounds
