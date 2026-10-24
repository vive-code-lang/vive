import Colang.Client

/-!
A live slot promises a lower bound on the capacity of its backing allocation.
The concrete allocation can be larger. Each slot's vacancy is exact, including
the distinction between a vacant local and a live zero-length buffer.
-/
namespace Colang.Capacity

open Client (Context Code)
open Resource (Op checkOp)

def slotBelow : Option Nat → Option Nat → Bool
  | none, none => true
  | some a, some b => decide (a ≤ b)
  | _, _ => false

def below : Context → Context → Bool
  | [], [] => true
  | a :: as, b :: bs => slotBelow a b && below as bs
  | _, _ => false

/-- Combine the size guarantees on two incoming edges, requiring the same
    ownership shape. A live slot keeps the minimum of its two capacities. -/
def meet : Context → Context → Option Context
  | [], [] => some []
  | none :: as, none :: bs => (meet as bs).map (none :: ·)
  | some a :: as, some b :: bs => (meet as bs).map (some (min a b) :: ·)
  | _, _ => none

@[simp] theorem below_refl (c : Context) : below c c = true := by
  induction c with
  | nil => rfl
  | cons head _ ih => cases head <;> simp [below, slotBelow, ih]

/-- A join retains all capacity guarantees shared by the incoming contexts. -/
theorem meet_glb {a b common : Context} (h : meet a b = some common) (lower : Context) :
    below lower common = true ↔ below lower a = true ∧ below lower b = true := by
  induction a generalizing b common lower with
  | nil => cases b <;> simp_all [meet]
  | cons x xs ih =>
    cases b with
    | nil => cases x <;> simp [meet] at h
    | cons y ys =>
      cases tail : meet xs ys with
      | none => cases x <;> cases y <;> simp [meet, tail] at h
      | some joined =>
        cases x <;> cases y <;> simp [meet, tail] at h <;> subst common
        all_goals
          cases lower with
          | nil => simp [below]
          | cons u us =>
            have rest := ih tail us
            cases u <;> simp [below, slotBelow, rest, Nat.le_min, and_assoc, and_left_comm, and_comm]

theorem meet_below {a b common : Context} (h : meet a b = some common) :
    below common a = true ∧ below common b = true :=
  (meet_glb h common).mp (below_refl common)

theorem below_trans {a b c : Context} (ab : below a b = true) (bc : below b c = true) :
    below a c = true := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [below]
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      cases c with
      | nil => contradiction
      | cons z zs =>
        obtain ⟨hxy, rest⟩ := Bool.and_eq_true_iff.mp ab
        obtain ⟨hyz, rest'⟩ := Bool.and_eq_true_iff.mp bc
        refine Bool.and_eq_true_iff.mpr ⟨?_, ih rest rest'⟩
        cases x <;> cases y <;> cases z <;> simp_all [slotBelow] <;> omega

theorem empty_mono {a b : Context} (ab : below a b = true) (empty : a.all Option.isNone = true) :
    b.all Option.isNone = true := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [below]
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hxy, rest⟩ := Bool.and_eq_true_iff.mp ab
      obtain ⟨ex, et⟩ := Bool.and_eq_true_iff.mp empty
      refine Bool.and_eq_true_iff.mpr ⟨?_, ih rest et⟩
      cases x <;> cases y <;> simp_all [slotBelow]

private theorem lookup {a b : Context} {i : Nat} {u : Option Nat}
    (ab : below a b = true) (ha : a[i]? = some u) :
    ∃ v, b[i]? = some v ∧ slotBelow u v = true := by
  induction i generalizing a b with
  | zero => cases a <;> cases b <;> simp_all [below]
  | succ i ih =>
    cases a <;> cases b <;> simp_all [below]
    exact ih ab.2 ha

private theorem get_live {a b : Context} {i x : Nat} (ab : below a b = true)
    (ha : a[i]? = some (some x)) : ∃ y, b[i]? = some (some y) ∧ x ≤ y := by
  obtain ⟨v, hv, fit⟩ := lookup ab ha
  cases v <;> simp_all [slotBelow]

private theorem get_vacant {a b : Context} {i : Nat} (ab : below a b = true)
    (ha : a[i]? = some none) : b[i]? = some none := by
  obtain ⟨v, hv, fit⟩ := lookup ab ha
  cases v <;> simp_all [slotBelow]

private theorem set_below {a b : Context} (ab : below a b = true) (i : Nat)
    (h : slotBelow u v = true) : below (a.set i u) (b.set i v) = true := by
  induction i generalizing a b with
  | zero => cases a <;> cases b <;> simp_all [below]
  | succ i ih =>
    cases a <;> cases b <;> simp_all [below]

/-- Every resource step on a weaker context replays on the larger buffers.
    The same slot is cleared or moved on both sides. -/
theorem checkOp_mono {lower actual out : Context} (op : Op) (le : below lower actual = true)
    (h : checkOp op lower = some out) :
    ∃ out', checkOp op actual = some out' ∧ below out out' = true := by
  cases op with
  | use i | finish i =>
    cases hl : lower[i]? with
    | none => simp [checkOp, hl] at h
    | some u =>
      cases u with
      | none => simp [checkOp, hl] at h
      | some x =>
        obtain ⟨y, hy, _⟩ := get_live le hl
        simp only [checkOp, hl, Option.some.injEq] at h
        subst out
        simp [checkOp, hy, le, set_below le i (show slotBelow none none = true from rfl)]
  | move i j =>
    cases hl : lower[i]? with
    | none => simp [checkOp, hl] at h
    | some u =>
      cases u with
      | none => simp [checkOp, hl] at h
      | some x =>
        obtain ⟨y, hy, hxy⟩ := get_live le hl
        have cleared := set_below le i (show slotBelow none none = true from rfl)
        cases hd : (lower.set i none)[j]? with
        | none => simp [checkOp, hl, hd] at h
        | some v =>
          cases v with
          | some z => simp [checkOp, hl, hd] at h
          | none =>
            have vacant := get_vacant cleared hd
            have moved := set_below cleared j (show slotBelow (some x) (some y) = true from decide_eq_true hxy)
            simp_all [checkOp]

private theorem fits_mono (w : Call.Window) {lower actual : Context} (le : below lower actual = true)
    (ok : w.fits (fun i => lower[i]?.join) = true) :
    w.fits (fun i => actual[i]?.join) = true := by
  cases hl : lower[w.slot]? with
  | none => simp [Call.Window.fits, hl] at ok
  | some u =>
    cases u with
    | none => simp [Call.Window.fits, hl] at ok
    | some x =>
      obtain ⟨y, hy, hxy⟩ := get_live le hl
      simp [Call.Window.fits, hl, hy] at ok ⊢
      exact Nat.le_trans ok hxy

/-- Increasing a slot's capacity preserves every admitted window. Slot
    identities, starts, and lengths are identical on the two sides, so
    the existing disjointness proof applies. -/
theorem admits_mono (a : Call.Args r s) {lower actual : Context} (le : below lower actual = true)
    (ok : Call.admits a (fun i => lower[i]?.join) = true) :
    Call.admits a (fun i => actual[i]?.join) = true := by
  simp only [Call.admits, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
  exact ⟨fits_mono _ le ok.1, fun i => ⟨fits_mono _ le (ok.2 i).1, (ok.2 i).2⟩⟩

theorem checkTo_mono (c : Code) (post : Context → Bool)
    (mono : ∀ {a b}, below a b = true → post a = true → post b = true)
    {lower actual} (le : below lower actual = true) (ok : Client.checkTo post lower c = true) :
    Client.checkTo post actual c = true := by
  induction c generalizing lower actual with
  | ret => exact mono le ok
  | resource op next ih =>
    cases h : checkOp op lower with
    | none => simp [Client.checkTo, h] at ok
    | some out =>
      obtain ⟨out', h', outLe⟩ := checkOp_mono op le h
      simpa [Client.checkTo, h'] using ih outLe (by simpa [Client.checkTo, h] using ok)
  | loop a body next ih =>
    obtain ⟨safe, cont⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨admits_mono a le safe, ih le cont⟩

end Colang.Capacity
