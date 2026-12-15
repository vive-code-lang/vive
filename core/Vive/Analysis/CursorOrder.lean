-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic
import Vive.Analysis.FrameJoin
import Vive.Analysis.Bounds.Primitive

namespace Vive.Analysis.Cursor

open System

/-- A word value or the current length of an owner at this program point. -/
inductive Term where
  | word (a : Arg)
  | size (slot : Nat)
  deriving DecidableEq, Hashable, Repr

def value (x : State) (a : Arg) : Word := (a.eval x).getD 0

def extent (x : State) (s : Nat) : Nat :=
  match x[s]?.map Row.val with
  | some (.owner _ cells) => cells.size
  | _ => 0

def Term.val (x : State) : Term → Nat
  | .word a => (value x a).toNat
  | .size s => extent x s

def Term.uses (dst : Nat) : Term → Bool
  | .word (.reg i) | .size i => i == dst
  | .word (.lit _) => false

abbrev Others (d : Nat) (x y : State) := ∀ j, j ≠ d → y[j]? = x[j]?

theorem value_other {t : Term} (same : Others d x y) (other : t.uses d = false) : t.val y = t.val x := by
  cases t with
  | word a =>
    cases a with
    | lit => rfl
    | reg i =>
      have ne : i ≠ d := by simpa [Term.uses] using other
      simp [Term.val, value, Vive.Core.IR.Arg.eval, getWord?, same i ne]
  | size s =>
    have ne : s ≠ d := by simpa [Term.uses] using other
    simp [Term.val, extent, same s ne]

theorem value_of_bound (h : Bounds.InBounds x s i) :
    (Term.word i).val x < (Term.size s).val x := by
  obtain ⟨r,epoch,cells,v,hit,owner,atIndex,bound⟩ := h
  simpa [Term.val, value, extent, hit, owner, atIndex] using bound

theorem bound_of_value (lt : (Term.word i).val x < (Term.size s).val x)
    (atIndex : i.eval x = some v) : Bounds.InBounds x s i := by
  cases hit : x[s]? with
  | none => simp [Term.val, extent, hit] at lt
  | some r =>
    cases r with | mk bank next val receipts saved =>
      cases val with
      | vacant | variant | word => simp [Term.val, extent, hit] at lt
      | owner epoch cells =>
        exact ⟨_,epoch,cells,v,hit,rfl,atIndex,by simpa [Term.val, extent, value, hit, atIndex] using lt⟩

/-- Strict order also supplies weak order at a join with an equal predecessor. -/
inductive Order where
  | unknown | weak | strict
  deriving DecidableEq, Repr, Inhabited

def Order.holds : Order → Nat → Nat → Prop
  | .unknown, _, _ => True
  | .weak, a, b => a ≤ b
  | .strict, a, b => a < b

def Order.meet : Order → Order → Order
  | .unknown, _ | _, .unknown => .unknown
  | .strict, .strict => .strict
  | _, _ => .weak

def Order.best : Order → Order → Order
  | .strict, _ | _, .strict => .strict
  | .weak, _ | _, .weak => .weak
  | _, _ => .unknown

theorem Order.meet_right {p q : Order} (h : q.holds a b) : (p.meet q).holds a b := by
  cases p <;> cases q <;> simp_all [Order.meet, Order.holds] <;> omega

theorem Order.best_sound {p q : Order} (hp : p.holds a b) (hq : q.holds a b) :
    (p.best q).holds a b := by cases p <;> cases q <;> simp_all [Order.best, Order.holds]

def Order.known : Order → Bool
  | .unknown => false
  | _ => true

theorem Order.le_of_known {o : Order} (h : o.holds a b) (known : o.known = true) : a ≤ b := by
  cases o <;> simp_all [Order.holds, Order.known] <;> omega

def intrinsic (a b : Term) : Order :=
  match a, b with
  | .word (.lit u), .word (.lit v) =>
    if u < v then .strict else if u = v then .weak else .unknown
  | _, _ => if a = b ∨ a = .word (.lit 0) then .weak else .unknown

theorem intrinsic_sound (a b : Term) : (intrinsic a b).holds (a.val x) (b.val x) := by
  unfold intrinsic
  split
  · split
    · exact UInt64.lt_iff_toNat_lt.mp (by assumption)
    · split
      · rename_i h
        subst_vars
        exact Nat.le_refl _
      · trivial
  · split
    · rename_i h
      rcases h with h | h <;> subst_vars
      · exact Nat.le_refl _
      · exact Nat.zero_le _
    · trivial

abbrev Key := Term × Term
abbrev Facts := Array Order

/-- The tracked keys are fixed for a procedure. The optional hash lookup is an
    acceleration of the checked array lookup, and has no semantic authority. -/
structure Domain where
  terms : Array Term
  keys : Array Key
  positions : _root_.Std.HashMap Key Nat

/-- Only words can be cursor positions. Literal-to-literal order and a
    term's relation to itself are known without storing a cell. -/
private def track : Term → Term → Bool
  | .size _, _ | .word (.lit _), .word (.lit _) => false
  | a, b => a != b

def Domain.ofTerms (terms : Array Term) : Domain := Id.run do
  let mut keys := #[]
  let mut positions : _root_.Std.HashMap Key Nat := {}
  for a in terms do
    for b in terms do
      if track a b then
        positions := positions.insert (a,b) keys.size
        keys := keys.push (a,b)
  return ⟨terms, keys, positions⟩

def Valid (d : Domain) (facts : Facts) (x : State) :=
  ∀ {j : Nat} {a b : Term} {o : Order}, d.keys[j]? = some (a,b) → facts[j]? = some o → o.holds (a.val x) (b.val x)

def Domain.read (d : Domain) (facts : Facts) (a b : Term) : Order :=
  let k := (a,b)
  let i := d.positions[k]?.getD d.keys.size
  let stored := if d.keys[i]? = some k then facts[i]?.getD .unknown else .unknown
  (intrinsic a b).best stored

theorem Domain.read_sound (valid : Valid d facts x) (a b : Term) :
    (d.read facts a b).holds (a.val x) (b.val x) := by
  unfold Domain.read
  dsimp only
  apply Order.best_sound (intrinsic_sound a b)
  split
  · rename_i hit
    generalize cell : facts[d.positions[(a,b)]?.getD d.keys.size]? = v
    cases v with
    | none => trivial
    | some o => exact valid hit cell
  · trivial

def join (left right : Facts) :=
  FrameJoin.zipWith Order.meet
    (fun old y => if y == .unknown || old () == .strict || old () == y then none else some (old ()))
    (by intro x y; cases x <;> cases y <;> decide) left right

theorem join_right (h : Valid d right x) : Valid d (join left right) x := by
  intro i a b o key cell
  obtain ⟨_,_,_,hr,rfl⟩ := Array.getElem?_zipWith_eq_some.mp cell
  exact Order.meet_right (h key hr)

end Vive.Analysis.Cursor
