-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.SystemOps

/-! Observations about heap rows, word operands and individual machine steps. -/
namespace Vive.Analysis.Bounds

open System

/-- The final element lies strictly inside the descriptor. Offset arithmetic
    is mathematical, including when the machine-word index is near its limit. -/
def InBounds (x : State) (slot : Nat) (idx : Arg) (last : Nat := 0) : Prop :=
  ∃ row epoch cells v, x[slot]? = some row ∧ row.val = .owner epoch cells ∧
    idx.eval x = some v ∧ v.toNat + last < cells.size

def LengthIs (x : State) (slot length : Nat) : Prop :=
  ∃ row epoch cells, x[slot]? = some row ∧ row.val = .owner epoch cells ∧ cells.size = length

theorem length_inBounds_lit (extent : LengthIs x s n) (bound : i.toNat < n) :
    InBounds x s (.lit i) := by
  obtain ⟨row, epoch, cells, atSlot, owner, len⟩ := extent
  exact ⟨row, epoch, cells, i, atSlot, owner, rfl, len ▸ bound⟩

theorem load_success_bound {dst s : Nat} {idx : Arg}
    (step : exec (.load dst s idx) x env = some (true, y)) : InBounds x s idx := by
  cases v : idx.eval x with
  | none => simp [exec, v] at step
  | some v' =>
    cases row : x[s]? with
    | none => simp [exec, v, row] at step
    | some r =>
      cases val : r.val with
      | vacant | variant | word _ => simp [exec, v, row, val, Val.kind] at step
      | owner epoch cells =>
        by_cases bound : v'.toNat < cells.size
        · exact ⟨r, epoch, cells, v', row, val, v, bound⟩
        · simp [exec, v, row, val, Val.kind, Row.read?, Array.getElem?_eq_none (Nat.le_of_not_gt bound)] at step

/-- Refusal leaves every row alone. A successful store changes one cell
and retains the owner's bank, epoch and length. -/
inductive StoreEffect (x : State) (slot : Nat) (index value : Arg) : Bool → State → Prop where
  | refused : StoreEffect x slot index value false x
  | written (offset word : Word) (row : Row) (epoch : Nat) (cells : Array Word)
      (hi : index.eval x = some offset) (hv : value.eval x = some word)
      (found : x[slot]? = some row) (owner : row.val = .owner epoch cells)
      (fits : offset.toNat < cells.size) :
      StoreEffect x slot index value true
        (x.set slot {row with val := .owner epoch (cells.setIfInBounds offset.toNat word)})

theorem store_effect (step : exec (.store s i a) x env = some (ok, y)) :
    StoreEffect x s i a ok y := by
  simp only [exec, Option.bind_eq_bind, Option.bind_eq_some] at step
  obtain ⟨offset, hi, word, hv, row, hit, step⟩ := step
  cases owner : row.val with
  | vacant | variant | word _ => simp [owner, Val.kind] at step
  | owner e cells =>
    by_cases bound : offset.toNat < cells.size
    · simp [Val.kind, Row.write?, owner, bound] at step
      obtain ⟨rfl,rfl⟩ := step
      exact .written offset word row e cells hi hv hit owner bound
    · simp [Val.kind, Row.write?, owner, bound] at step
      obtain ⟨rfl,rfl⟩ := step
      exact .refused

theorem store_success_bound (step : exec (.store s idx value) x env = some (true, y)) :
    InBounds x s idx := by
  cases store_effect step with
  | written i _ r e cells hi _ hit owner bound => exact ⟨r, e, cells, i, hit, owner, hi, bound⟩

theorem inBounds_load {dst : Nat} (safe : InBounds x s i) :
    ∃ y, exec (.load dst s i) x env = some (true, y) := by
  obtain ⟨r,e,c,v,atSlot,owner,index,bound⟩ := safe
  simp only [Nat.add_zero] at bound
  exact ⟨putWord x dst c[v.toNat], by simp [exec, index, atSlot, owner, Val.kind, Row.read?, Array.getElem?_eq_getElem bound]⟩

theorem inBounds_store (safe : InBounds x s i) (operand : a.eval x = some v) :
    ∃ y, exec (.store s i a) x env = some (true, y) := by
  obtain ⟨r,e,c,i',atSlot,owner,index,bound⟩ := safe
  simp only [Nat.add_zero] at bound
  exact ⟨x.set s {r with val := .owner e (c.setIfInBounds i'.toNat v)}, by simp [exec, index, operand, atSlot, owner, Val.kind, Row.write?, bound]⟩

private theorem allocated (step : exec (.allocate s a) x env = some (true, y)) :
    ∃ n, a.eval x = some n ∧ LengthIs y s n.toNat := by
  simp only [exec, Option.bind_eq_bind, Option.bind_eq_some] at step
  obtain ⟨n, amount, r, hit, step⟩ := step
  cases env <;> simp [Row.alloc?] at step
  obtain rfl := step
  let out := {r with next := r.next + 1, val := .owner r.next (Array.replicate n.toNat 0)}
  exact ⟨n, amount, out, _, _, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose,
    rfl, Array.size_replicate ..⟩

theorem allocate_success_length (step : exec (.allocate s (.lit n)) x env = some (true, y)) :
    LengthIs y s n.toNat := by
  obtain ⟨_, amount, extent⟩ := allocated step
  cases amount
  exact extent

private theorem set_owner_keeps_args {dst : Nat} {old out : Row} {before after : Array Word}
    (hit : x[dst]? = some old) (oldOwner : old.val = .owner e before)
    (newOwner : out.val = .owner e after) (a : Arg) : a.eval (x.set dst out) = a.eval x := by
  cases a with
  | lit => rfl
  | reg j =>
    by_cases same : dst = j
    · subst j
      have atDst := (List.getElem?_eq_some_iff.mp hit).choose
      simp [Vive.Core.IR.Arg.eval, getWord?, List.getElem?_set_self atDst, hit, oldOwner, newOwner]
    · simp [Vive.Core.IR.Arg.eval, getWord?, List.getElem?_set_ne same]

private theorem set_owner_keeps_facts {dst : Nat} {old out : Row} {before after : Array Word}
    (hit : x[dst]? = some old) (oldOwner : old.val = .owner e before)
    (newOwner : out.val = .owner e after) (len : after.size = before.size) :
    (∀ {s i last}, InBounds x s i last → InBounds (x.set dst out) s i last) ∧
    (∀ {s n}, LengthIs x s n → LengthIs (x.set dst out) s n) ∧
    (∀ a : Arg, a.eval (x.set dst out) = a.eval x) := by
  have atDst := List.getElem?_eq_some_iff.mp hit
  have eval := set_owner_keeps_args hit oldOwner newOwner
  have extent : ∀ {s n}, LengthIs x s n → LengthIs (x.set dst out) s n := by
    rintro s n ⟨row, epoch, cells, found, owner, size⟩
    by_cases same : dst = s
    · subst s
      cases Option.some.inj (hit.symm.trans found)
      cases oldOwner.symm.trans owner
      exact ⟨out, e, after, List.getElem?_set_self atDst.choose, newOwner, len.trans size⟩
    · exact ⟨row, epoch, cells, (List.getElem?_set_ne same).trans found, owner, size⟩
  refine ⟨?_, extent, eval⟩
  rintro s i last ⟨row, epoch, cells, v, found, owner, value, bound⟩
  obtain ⟨row', epoch', cells', found', owner', same⟩ :=
    extent (s := s) (n := cells.size) ⟨row, epoch, cells, found, owner, rfl⟩
  exact ⟨row', epoch', cells', v, found', owner', (eval i).trans value, same ▸ bound⟩

/-- Stores preserve the destination’s length and all access bounds on both exits. -/
theorem store_keeps_facts {s : Nat} {idx value : Arg}
    (step : exec (.store s idx value) x env = some (b, y)) :
    (∀ {slot i last}, InBounds x slot i last → InBounds y slot i last) ∧
    (∀ {slot n}, LengthIs x slot n → LengthIs y slot n) ∧
    (∀ arg : Arg, arg.eval y = arg.eval x) := by
  cases store_effect step with
  | refused => exact ⟨fun h => h, fun h => h, fun _ => rfl⟩
  | written _ _ _ _ _ _ _ hit owner _ =>
    exact set_owner_keeps_facts hit owner rfl Array.size_setIfInBounds

theorem store_success_next_bound (step : exec (.store s idx value) x env = some (true, y)) :
    InBounds y s idx := (store_keeps_facts step).1 (store_success_bound step)

def writeSlot? : Op → Option Nat
  | .set d _ | .ctz d _ | .bin _ d _ _ | .load d _ _ | .allocate d _
  | .grow d _ | .release d | .clear d => some d
  | _ => none

private def WritesOnly (x y : State) (dst : Nat) (b : Bool) : Prop :=
  (∀ j, j ≠ dst → y[j]? = x[j]?) ∧ (b = false → y = x)

private theorem writes_set (x : State) (d : Nat) (r : Row) : WritesOnly x (x.set d r) d true :=
  ⟨fun _ other => List.getElem?_set_ne other.symm, by simp⟩

private theorem writes_word (x : State) (d : Nat) (v : Word) : WritesOnly x (putWord x d v) d true :=
  ⟨fun _ other => List.getElem?_modify_ne _ _ other.symm, by simp⟩

private theorem writes_none (x : State) (d : Nat) : WritesOnly x x d false :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem write_slot_effect (classified : writeSlot? op = some dst)
    (step : exec op x env = some (b,y)) :
    (∀ j, j ≠ dst → y[j]? = x[j]?) ∧ (b = false → y = x) := by
  change WritesOnly x y dst b
  cases op <;> cases classified <;>
    simp only [exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some,
      Option.some.injEq, Prod.mk.injEq] at step
  case set | ctz => obtain ⟨_,_,_,_,rfl,rfl⟩ := step; exact writes_word ..
  case bin => obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := step; exact writes_word ..
  case clear => obtain ⟨_,_,rfl,rfl⟩ := step; exact writes_set ..
  case release => obtain ⟨_,_,_,_,rfl,rfl⟩ := step; exact writes_set ..
  case allocate =>
    obtain ⟨_,_,_,_,step⟩ := step
    split at step
    · obtain ⟨_,_,rfl,rfl⟩ := step; exact writes_set ..
    · obtain ⟨rfl,rfl⟩ := step; exact writes_none ..
  case grow =>
    obtain ⟨_,_,_,_,step⟩ := step
    split at step
    · contradiction
    · split at step
      · obtain ⟨out, _, result⟩ := Option.bind_eq_some.mp step
        cases Option.some.inj result
        exact writes_set ..
      · obtain ⟨rfl,rfl⟩ := step; exact writes_none ..
  case load =>
    obtain ⟨_,_,_,_,step⟩ := step
    split at step
    · contradiction
    · split at step <;> obtain ⟨rfl,rfl⟩ := step
      · exact writes_word ..
      · exact writes_none ..

def AtLeast (x : State) (slot : Nat) (a : Arg) : Prop :=
  ∃ v n, a.eval x = some v ∧ LengthIs x slot n ∧ v.toNat ≤ n

private theorem eval_other {a : Arg} {dst : Nat} {x y : State} (other : a ≠ .reg dst) (rows : ∀ j, j ≠ dst → y[j]? = x[j]?) :
    a.eval y = a.eval x := by
  cases a with
  | lit => rfl
  | reg j =>
    have h : j ≠ dst := fun same => other (same ▸ rfl)
    simp [Vive.Core.IR.Arg.eval, getWord?, rows j h]

/-- The request operand must survive allocation to be named on its successor. -/
theorem alloc_lower (other : a ≠ .reg s)
    (step : exec (.allocate s a) x env = some (true, y)) : AtLeast y s a := by
  have same := eval_other other (write_slot_effect (by rfl : writeSlot? (.allocate s a) = some s) step).1
  obtain ⟨v, amount, extent⟩ := allocated step
  exact ⟨v, v.toNat, same.trans amount, extent, Nat.le_refl _⟩

private theorem grow_success (step : exec (.grow s a) x env = some (true, y)) :
    ∃ v r e cells, a.eval x = some v ∧ x[s]? = some r ∧ r.val = .owner e cells ∧
      y = x.set s {r with val := .owner e (cells ++ Array.replicate (v.toNat - cells.size) 0)} := by
  cases ev : a.eval x with
  | none => simp [exec, ev] at step
  | some v =>
    cases hit : x[s]? with
    | none => simp [exec, ev, hit] at step
    | some r =>
      cases owner : r.val with
      | vacant | variant | word _ => simp [exec, ev, hit, owner, Val.kind] at step
      | owner e cells =>
        cases env <;> simp [exec, ev, hit, owner, Val.kind, Row.grow?] at step
        exact ⟨v, r, e, cells, rfl, rfl, owner, step.symm⟩

private theorem grow_effect (step : exec (.grow s a) x env = some (true, y)) :
    AtLeast y s a ∧ (∀ q : Arg, q.eval y = q.eval x) ∧
      ∀ {slot n}, LengthIs x slot n → ∃ m, LengthIs y slot m ∧ n ≤ m := by
  obtain ⟨v, r, e, cells, request, hit, owner, rfl⟩ := grow_success step
  let grown := cells ++ Array.replicate (v.toNat - cells.size) 0
  let out := {r with val := .owner e grown}
  have present : (x.set s out)[s]? = some out :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose
  have size : grown.size = cells.size + (v.toNat - cells.size) := by simp [grown]
  have extent : LengthIs (x.set s out) s grown.size := ⟨out, e, grown, present, rfl, rfl⟩
  have eval := set_owner_keeps_args (out := out) hit owner rfl
  refine ⟨⟨v, grown.size, (eval a).trans request, extent, by omega⟩, eval, ?_⟩
  rintro slot n ⟨row, epoch, before, found, tag, length⟩
  by_cases same : s = slot
  · subst slot
    cases Option.some.inj (hit.symm.trans found)
    cases owner.symm.trans tag
    exact ⟨grown.size, extent, by omega⟩
  · exact ⟨n, ⟨row, epoch, before, (List.getElem?_set_ne same).trans found, tag, length⟩, Nat.le_refl _⟩

theorem grow_lower (step : exec (.grow s a) x env = some (true, y)) : AtLeast y s a :=
  (grow_effect step).1

/-- The previous length can exceed the request. No witness assumes the result
has exactly the requested size. -/
theorem grow_keeps_bounds (step : exec (.grow s a) x env = some (true, y)) :
    (∀ {slot i last}, InBounds x slot i last → InBounds y slot i last) ∧
    (∀ {slot q}, AtLeast x slot q → AtLeast y slot q) := by
  obtain ⟨_, eval, extent⟩ := grow_effect step
  constructor
  · rintro slot i last ⟨r, e, cells, v, found, owner, value, lt⟩
    obtain ⟨_, ⟨r', e', cells', found', owner', size⟩, more⟩ :=
      extent (slot := slot) (n := cells.size) ⟨r, e, cells, found, owner, rfl⟩
    exact ⟨r', e', cells', v, found', owner', (eval i).trans value, by omega⟩
  · rintro slot q ⟨v, n, value, before, le⟩
    obtain ⟨m, after, more⟩ := extent before
    exact ⟨v, m, (eval q).trans value, after, Nat.le_trans le more⟩

theorem test_effect (step : exec (.test cmp a b) x env = some (ok, y)) :
    y = x ∧ ∃ u v, a.eval x = some u ∧ b.eval x = some v ∧ cmp.eval u v = ok := by
  simp only [exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some,
    Option.some.injEq, Prod.mk.injEq] at step
  obtain ⟨u, hu, v, hv, outcome, rfl⟩ := step
  exact ⟨rfl, u, v, hu, hv, outcome⟩

inductive Fact where
  | access (owner : Nat) (index : Arg) (last : Nat := 0)
  | length (owner : Nat) (size : Word)
  | floor (owner : Nat) (bound : Arg)
  deriving DecidableEq, Repr

abbrev Facts := List Fact

def Fact.holds (x : State) : Fact → Prop
  | .access s i last => InBounds x s i last
  | .length s n => LengthIs x s n.toNat
  | .floor s a => AtLeast x s a

def Holds (facts : Facts) (x : State) : Prop := ∀ f ∈ facts, f.holds x

end Vive.Analysis.Bounds
