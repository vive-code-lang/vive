import Vive.Model.Scheduler
import Vive.Analysis.CallEffects
import Vive.Analysis.Flow

namespace Vive.Analysis.Bounds

open Vive.Model.Optimization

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
      | vacant | word _ => simp [exec, v, row, val, Val.kind] at step
      | owner epoch cells =>
        by_cases bound : v'.toNat < cells.size
        · exact ⟨r, epoch, cells, v', row, val, v, bound⟩
        · simp [exec, v, row, val, Val.kind, Row.read?, Array.getElem?_eq_none (Nat.le_of_not_gt bound)] at step

theorem store_success_bound {s : Nat} {idx value : Arg}
    (step : exec (.store s idx value) x env = some (true, y)) : InBounds x s idx := by
  cases v : idx.eval x with
  | none => simp [exec, v] at step
  | some v' =>
    cases w : value.eval x with
    | none => simp [exec, v, w] at step
    | some w' =>
      cases row : x[s]? with
      | none => simp [exec, v, w, row] at step
      | some r =>
        cases val : r.val with
        | vacant | word _ => simp [exec, v, w, row, val, Val.kind] at step
        | owner epoch cells =>
          by_cases bound : v'.toNat < cells.size
          · exact ⟨r, epoch, cells, v', row, val, v, bound⟩
          · simp [exec, v, w, row, val, Val.kind, Row.write?, bound] at step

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

theorem allocate_success_length (step : exec (.allocate s (.lit n)) x env = some (true, y)) :
    LengthIs y s n.toNat := by
  cases row : x[s]? with
  | none => simp [exec, Vive.Core.IR.Arg.eval, row] at step
  | some r =>
    cases env with
    | false => simp [exec, Vive.Core.IR.Arg.eval, row] at step
    | true =>
      simp [exec, Vive.Core.IR.Arg.eval, row, Row.alloc?] at step
      obtain rfl := step
      refine ⟨{r with next := r.next+1, val := .owner r.next (Array.replicate n.toNat 0)}, r.next, _, ?_, rfl, Array.size_replicate ..⟩
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp row).choose


private theorem set_owner_keeps_facts {dst : Nat} {old out : Row} {before after : Array Word}
    (hit : x[dst]? = some old) (oldOwner : old.val = .owner e before)
    (newOwner : out.val = .owner e after) (len : after.size = before.size) :
    (∀ {s i last}, InBounds x s i last → InBounds (x.set dst out) s i last) ∧
    (∀ {s n}, LengthIs x s n → LengthIs (x.set dst out) s n) ∧
    (∀ a : Arg, a.eval (x.set dst out) = a.eval x) := by
  have atDst := List.getElem?_eq_some_iff.mp hit
  have eval : ∀ a : Arg, a.eval (x.set dst out) = a.eval x := by
    intro a
    cases a with
    | lit => rfl
    | reg j =>
      by_cases same : dst = j
      · subst j
        simp [Vive.Core.IR.Arg.eval, getWord?, List.getElem?_set_self atDst.choose, hit, oldOwner, newOwner]
      · simp [Vive.Core.IR.Arg.eval, getWord?, List.getElem?_set_ne same]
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

/-- A store changes contents only; even facts about the destination's length
and bounds survive on either return edge. -/
theorem store_keeps_facts {s : Nat} {idx value : Arg}
    (step : exec (.store s idx value) x env = some (b, y)) :
    (∀ {slot i last}, InBounds x slot i last → InBounds y slot i last) ∧
    (∀ {slot n}, LengthIs x slot n → LengthIs y slot n) ∧
    (∀ arg : Arg, arg.eval y = arg.eval x) := by
  cases v : idx.eval x with
  | none => simp [exec, v] at step
  | some index =>
    cases w : value.eval x with
    | none => simp [exec, v, w] at step
    | some word =>
      cases row : x[s]? with
      | none => simp [exec, v, w, row] at step
      | some r =>
        cases val : r.val with
        | vacant | word _ => simp [exec, v, w, row, val, Val.kind] at step
        | owner epoch cells =>
          by_cases bound : index.toNat < cells.size
          · simp [exec, v, w, row, val, Val.kind, Row.write?, bound] at step
            obtain ⟨rfl,rfl⟩ := step
            exact set_owner_keeps_facts row val rfl Array.size_setIfInBounds
          · simp [exec, v, w, row, val, Val.kind, Row.write?, bound] at step
            obtain ⟨rfl,rfl⟩ := step
            exact ⟨fun h => h, fun h => h, fun _ => rfl⟩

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
  cases amount : a.eval x with
  | none => simp [exec, amount] at step
  | some v =>
    cases hit : x[s]? with
    | none => simp [exec, amount, hit] at step
    | some r =>
      cases env <;> simp [exec, amount, hit, Row.alloc?] at step
      cases step
      let out : Row := {r with next := r.next + 1, val := .owner r.next (Array.replicate v.toNat 0)}
      refine ⟨v, v.toNat, same.trans amount, ⟨out, r.next, _, ?_, rfl, Array.size_replicate ..⟩, Nat.le_refl _⟩
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose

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
      | vacant | word _ => simp [exec, ev, hit, owner, Val.kind] at step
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
  have eval : ∀ q : Arg, q.eval (x.set s out) = q.eval x := by
    intro q
    cases q with
    | lit => rfl
    | reg j =>
      by_cases same : s = j
      · subst j; simp [Vive.Core.IR.Arg.eval, getWord?, present, hit, owner, out]
      · simp [Vive.Core.IR.Arg.eval, getWord?, List.getElem?_set_ne same]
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


/-- A comparison against the capacity, or against a smaller literal, is sufficient. -/
def coversLimit (capacity limit : Arg) : Bool :=
  match capacity, limit with
  | .lit c, .lit l => decide (l.toNat ≤ c.toNat)
  | _, _ => decide (capacity = limit)

theorem coversLimit_values {capacity limit : Arg} (covers : coversLimit capacity limit = true)
    (capValue : capacity.eval x = some c) (limValue : limit.eval x = some l) :
    l.toNat ≤ c.toNat := by
  cases capacity <;> cases limit <;> simp [coversLimit] at covers
  case lit.lit =>
    cases Option.some.inj capValue
    cases Option.some.inj limValue
    exact covers
  case reg.reg =>
    subst_vars
    cases Option.some.inj (capValue.symm.trans limValue)
    exact Nat.le_refl _

theorem true_lt (step : exec (.test .lt i limit) x env = some (true, y)) :
    y = x ∧ ∃ vi vl, i.eval x = some vi ∧ limit.eval x = some vl ∧ vi.toNat < vl.toNat := by
  simp only [exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some,
    Option.some.injEq, Prod.mk.injEq, Vive.Core.IR.Cmp.eval, decide_eq_true_eq] at step
  obtain ⟨vi, index, vl, bound, lt, rfl⟩ := step
  exact ⟨rfl, vi, vl, index, bound, UInt64.lt_iff_toNat_lt.mp lt⟩

theorem set_literal (step : exec (.set dst (.lit v)) x env = some (true, y)) :
    (Vive.Core.IR.Arg.reg dst).eval y = some v := by
  cases hit : x[dst]? with
  | none => simp [exec, hit] at step
  | some row =>
    simp [exec, Vive.Core.IR.Arg.eval, hit] at step
    cases step
    simp [Vive.Core.IR.Arg.eval, getWord?, putWord, List.getElem?_modify, hit]

theorem inBounds_lt (lower : AtLeast x s capacity)
    (index : i.eval x = some vi) (limitValue : limit.eval x = some vl)
    (lt : vi.toNat < vl.toNat) (covers : coversLimit capacity limit = true) : InBounds x s i := by
  obtain ⟨c, n, capValue, extent, enough⟩ := lower
  have fits := coversLimit_values covers capValue limitValue
  obtain ⟨row, e, cells, hit, owner, size⟩ := extent
  exact ⟨row, e, cells, vi, hit, owner, index, by omega⟩

theorem inBounds_value (lower : AtLeast x s (.lit cap)) (index : i.eval x = some v)
    (lt : v.toNat < cap.toNat) : InBounds x s i :=
  inBounds_lt lower index (limit := .lit cap) rfl lt (by simp [coversLimit])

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

/-- Only identical facts on every incoming edge survive a CFG join. -/
def join (a b : Facts) : Facts := a.filter (b.contains ·)

theorem join_left (valid : Holds a x) : Holds (join a b) x :=
  fun f member => valid f (List.mem_filter.mp member).1

theorem join_right (valid : Holds b x) : Holds (join a b) x :=
  fun f member => valid f (List.contains_iff_mem.mp (List.mem_filter.mp member).2)

private def Fact.extent : Fact → Option (Nat × Arg)
  | .length s n => some (s,.lit n)
  | .floor s a => some (s,a)
  | .access .. => none

private theorem extent_sound {f : Fact} (h : f.holds x) (extent : f.extent = some (s,a)) : AtLeast x s a := by
  cases f <;> cases extent
  · exact ⟨_,_,rfl,h,Nat.le_refl _⟩
  · exact h

private def exceeds (v : Word) : Arg → Bool
  | .lit cap => decide (v.toNat < cap.toNat)
  | .reg _ => false

private def implies (slot : Nat) (index : Arg) (last : Nat) : Fact → Bool
  | .access s i endAt => decide (s = slot ∧ i = index ∧ last ≤ endAt)
  | .length s n | .floor s (.lit n) => match index with
    | .lit i => decide (s = slot ∧ i.toNat + last < n.toNat)
    | .reg _ => false
  | .floor _ (.reg _) => false

def proves (facts : Facts) (slot : Nat) (index : Arg) (last : Nat := 0) :=
  facts.any (implies slot index last)

theorem proves_inBounds (admitted : proves facts s i last = true) (valid : Holds facts x) : InBounds x s i last := by
  obtain ⟨f, hf, hit⟩ := List.any_eq_true.mp admitted
  have holds := valid f hf
  cases f with
  | access slot idx stop =>
    obtain ⟨rfl,rfl,le⟩ := of_decide_eq_true hit
    obtain ⟨row,e,c,v,found,owner,value,bound⟩ := holds
    exact ⟨row,e,c,v,found,owner,value,Nat.lt_of_le_of_lt (Nat.add_le_add_left le _) bound⟩
  | length slot len =>
    cases i with
    | reg => contradiction
    | lit w =>
      obtain ⟨rfl,bound⟩ := of_decide_eq_true hit
      obtain ⟨row,e,c,found,owner,size⟩ := holds
      exact ⟨row,e,c,w,found,owner,rfl,size ▸ bound⟩
  | floor slot cap =>
    cases cap <;> cases i <;> try contradiction
    obtain ⟨rfl,bound⟩ := of_decide_eq_true hit
    obtain ⟨v,n,hv,⟨row,e,c,found,owner,size⟩,floor⟩ := holds
    cases hv
    exact ⟨row,e,c,_,found,owner,rfl,by omega⟩

private def depends (f : Fact) (dst : Nat) : Bool :=
  match f with
  | .access s (.reg i) _ | .floor s (.reg i) => s == dst || i == dst
  | .access s _ _ | .length s _ | .floor s _ => s == dst

private def forget (dst : Nat) (facts : Facts) := facts.filter (!depends · dst)

private def Fact.retained (writes : List Nat) : Fact → Bool
  | .length s _ => !writes.contains s
  | .access s i _ | .floor s i => !writes.contains s && CallEffects.keeps writes i

private theorem retained_sound (valid : Holds facts x) (frame : CallEffects.Preserves writes x y) :
    Holds (facts.filter (Fact.retained writes)) y := by
  intro f member
  obtain ⟨found,retained⟩ := List.mem_filter.mp member
  have holds := valid f found
  cases f with
  | length s n =>
    have same : s ∉ writes := by simpa [Fact.retained, List.contains_iff_mem] using retained
    simpa only [Fact.holds, LengthIs, frame.row s same] using holds
  | access s i last | floor s i =>
    obtain ⟨owner,index⟩ := Bool.and_eq_true_iff.mp retained
    have same : s ∉ writes := by simpa [List.contains_iff_mem] using owner
    simpa only [Fact.holds, InBounds, AtLeast, LengthIs, frame.row s same, frame.arg index] using holds

private theorem forget_sound (valid : Holds facts x)
    (unchanged : ∀ j, j ≠ dst → y[j]? = x[j]?) : Holds (forget dst facts) y := by
  intro f member
  obtain ⟨mem, keep⟩ := List.mem_filter.mp member
  have holds := valid f mem
  cases f with
  | length s n =>
    have other : s ≠ dst := by simpa [depends] using keep
    obtain ⟨row,e,cells,hit,owner,size⟩ := holds
    exact ⟨row,e,cells,(unchanged _ other).trans hit,owner,size⟩
  | access s idx last =>
    obtain ⟨row,e,cells,v,hit,owner,value,bound⟩ := holds
    have other : s ≠ dst := by
      intro same; subst s; cases idx <;> simp [depends] at keep
    refine ⟨row,e,cells,v,(unchanged _ other).trans hit,owner,?_,bound⟩
    cases idx with
    | lit => exact value
    | reg i =>
      have separate : i ≠ dst := by simpa [depends, other] using keep
      simpa [Vive.Core.IR.Arg.eval, getWord?, unchanged _ separate] using value

  | floor s a =>
    have other : s ≠ dst := by intro same; subst s; cases a <;> simp [depends] at keep
    have argOther : a ≠ .reg dst := by intro same; rw [same] at keep; simp [depends] at keep
    obtain ⟨v,n,value,⟨r,e,c,hit,owner,size⟩,le⟩ := holds
    exact ⟨v,n,(eval_other argOther unchanged).trans value,
      ⟨r,e,c,(unchanged _ other).trans hit,owner,size⟩,le⟩

private theorem insert_sound (valid : Holds facts x) (new : f.holds x) : Holds (facts.insert f) x :=
  fun g hg => (List.mem_insert_iff.mp hg).elim (fun eq => eq ▸ new) (valid g)

/-- Spending a fact on every literal within a known extent would push the
extent itself out of the bounded fact set. -/
private def recordAccess (facts : Facts) (s : Nat) (i : Arg) : Facts :=
  if proves facts s i then facts else .access s i :: facts

private theorem record_sound (valid : Holds facts x) (safe : InBounds x s i) :
    Holds (recordAccess facts s i) x := by
  unfold recordAccess
  split
  · exact valid
  · intro f hf; cases List.mem_cons.mp hf with
    | inl same => exact same ▸ safe
    | inr old => exact valid f old

/-- A load supplies a fact about the input registers. Forget the destination
after adding it, including when the load replaces its own index. -/
private def afterRead (op : Op) (facts : Facts) : Facts :=
  match op with
  | .load _ s i => recordAccess facts s i
  | _ => facts

private theorem afterRead_sound (valid : Holds facts x) (step : exec op x env = some (true, y)) :
    Holds (afterRead op facts) x := by
  cases op <;> first | exact valid | exact record_sound valid (load_success_bound step)

/-- Only the success edge of allocation establishes extent. The failed
allocation keeps the previous state. -/
private def afterAlloc (op : Op) (facts : Facts) : Facts :=
  match op with
  | .allocate s (.lit n) => facts.insert (.length s n)
  | .allocate s (.reg i) => if i == s then facts else facts.insert (.floor s (.reg i))
  | _ => facts

private theorem afterAlloc_sound (valid : Holds facts y) (step : exec op x env = some (true, y)) :
    Holds (afterAlloc op facts) y := by
  cases op <;> try exact valid
  case allocate _ length =>
    cases length with
    | lit => exact insert_sound valid (allocate_success_length step)
    | reg i => simp only [afterAlloc]; split
               · exact valid
               · exact insert_sound valid (alloc_lower (by simp_all) step)

/-- Read and write effects apply to individual outgoing edges. Any other
operation is a barrier until its effect on slots has been established. -/
private def basicTransfer (op : Op) (facts : Facts) (ok : Bool) : Facts :=
  match writeSlot? op with
  | some dst =>
    if ok then afterAlloc op (forget dst (afterRead op facts)) else facts
  | none => match op with
    | .test .. => facts
    | .store s i _ => if ok then recordAccess facts s i else facts
    | _ => []

private theorem basicTransfer_sound (valid : Holds facts x) (step : exec op x env = some (b,y)) :
    Holds (basicTransfer op facts b) y := by
  unfold basicTransfer
  cases written : writeSlot? op with
  | some dst =>
    have effect := write_slot_effect written step
    cases b with
    | false => exact effect.2 rfl ▸ valid
    | true => exact afterAlloc_sound (forget_sound (afterRead_sound valid step) effect.1) step
  | none =>
    have none : Holds [] y := fun _ h => by cases h
    cases op <;> try exact none
    case test c a b =>
      simp only [exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some,
        Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨_,_,_,_, _, rfl⟩ := step
      exact valid
    case store s i value =>
      have kept := store_keeps_facts step
      have old : Holds facts y := by
        intro f member
        cases f with
        | length slot n => exact kept.2.1 (valid (.length slot n) member)
        | floor slot a =>
          obtain ⟨v,n,value,extent,le⟩ := valid (.floor slot a) member
          exact ⟨v,n,(kept.2.2 a).trans value,kept.2.1 extent,le⟩
        | access slot j last => exact kept.1 (valid (.access slot j last) member)
      cases b with
      | true => exact record_sound old (store_success_next_bound step)
      | false => exact old

/-- Generate the same access fact from either a literal index assignment or
a strict comparison against a known allocation extent. Intersection then
retains that fact when both the loop entry and backedge establish it. -/
private def promote (used : Nat → Arg → Bool) (facts : Facts) (i : Arg) (accepts : Arg → Bool) : Facts :=
  facts.foldl (fun out f => match f.extent with
    | some (s,a) => if used s i && accepts a then recordAccess out s i else out
    | none => out) facts

private theorem promote_sound (valid : Holds facts x)
    (admit : ∀ {s a}, AtLeast x s a → accepts a = true → InBounds x s i) :
    Holds (promote used facts i accepts) x := by
  let step (out : Facts) (f : Fact) := match f.extent with
    | some (s,a) => if used s i && accepts a then recordAccess out s i else out
    | none => out
  have one : ∀ f, f.holds x → ∀ out, Holds out x → Holds (step out f) x := by
    intro f h out ok
    unfold step
    cases bound : f.extent with
    | none => exact ok
    | some pair =>
      obtain ⟨s,a⟩ := pair
      change Holds (if used s i && accepts a then recordAccess out s i else out) x
      split
      · exact record_sound ok (admit (extent_sound h bound) (Bool.and_eq_true_iff.mp (by assumption)).2)
      · exact ok
  have all : ∀ fs out, Holds fs x → Holds out x → Holds (fs.foldl step out) x := by
    intro fs
    induction fs with
    | nil => exact fun _ _ h => h
    | cons f fs ih =>
      intro out good keep
      exact ih _ (fun g hg => good _ (List.mem_cons_of_mem _ hg))
        (one f (good f (by simp)) out keep)
  exact all facts facts valid valid

private def weakenLength (slot : Nat) : Fact → Fact
  | .length s n => if s == slot then .floor s (.lit n) else .length s n
  | f => f

private theorem grow_sound (valid : Holds facts x)
    (step : exec (.grow dst a) x env = some (true,y)) :
    Holds ((facts.map (weakenLength dst)).insert (.floor dst a)) y := by
  apply insert_sound (f := .floor dst a) _ (grow_lower step)
  intro f member
  obtain ⟨old,mem,rfl⟩ := List.mem_map.mp member
  have h := valid old mem
  have kept := grow_keeps_bounds step
  cases old with
  | access s i last => exact kept.1 h
  | floor s bound => exact kept.2 h
  | length s n =>
    by_cases same : s = dst
    · subst s; simp [weakenLength]
      exact kept.2 ⟨n,n.toNat,rfl,h,Nat.le_refl _⟩
    · simp [weakenLength, same]
      obtain ⟨r,e,c,hit,owner,size⟩ := h
      have effects := write_slot_effect (by rfl : writeSlot? (.grow dst a) = some dst) step
      exact ⟨r,e,c,(effects.1 s same).trans hit,owner,size⟩

def transferOp (op : Op) (facts : Facts) (ok : Bool) (used : Nat → Arg → Bool) : Facts :=
  let base := basicTransfer op facts ok
  if ok then match op with
    | .test .lt i limit => promote used base i (coversLimit · limit)
    | .set dst (.lit v) => promote used base (.reg dst) (exceeds v)
    | .grow s a => (facts.map (weakenLength s)).insert (.floor s a)
    | _ => base
  else base

theorem transferOp_sound (valid : Holds facts x) (step : exec op x env = some (b,y)) :
    Holds (transferOp op facts b used) y := by
  have base := basicTransfer_sound valid step
  cases b with
  | false => exact base
  | true =>
    cases op <;> try exact base
    case set dst value =>
      cases value with
      | reg => exact base
      | lit v =>
        apply promote_sound base
        intro s cap lower fits
        cases cap with
        | reg => contradiction
        | lit bound => exact inBounds_value lower (set_literal step) (of_decide_eq_true fits)
    case test c i limit =>
      cases c <;> try exact base
      obtain ⟨rfl,vi,vl,hv,hl,lt⟩ := true_lt step
      exact promote_sound base fun lower covers => inBounds_lt lower hv hl lt covers
    case grow => exact grow_sound valid step

open Language
private abbrev Block := Standard.Ctx × Instr Standard.Op Standard.Cut

inductive Effect where
  | unchanged
  | system (op : Op) (ok : Bool)
  | frame (writes : List Nat) (observed : Option Fact := none)
  | unknown

private def Effect.transfer (used : Nat → Arg → Bool) : Effect → Facts → Facts
  | .unchanged, f => f
  | .system op b, f => transferOp op f b used
  | .frame writes observed, f =>
    let kept := f.filter (Fact.retained writes)
    observed.elim kept (kept.insert ·)
  | .unknown, _ => []

/-- Both call exits restore the caller's suffix. Forks and linked primitives
may change any tracked row. -/
def Effect.permits : Effect → State → State → Prop
  | .unchanged, x, y => y = x
  | .system op b, x, y => ∃ env, exec op x env = some (b, y)
  | .frame writes observed, x, y => CallEffects.Preserves writes x y ∧ ∀ fact ∈ observed, fact.holds y
  | .unknown, _, _ => True

private theorem Effect.sound (effect : Effect) (valid : Holds facts x) (taken : effect.permits x y) :
    Holds (effect.transfer used facts) y := by
  cases effect with
  | unchanged => exact taken ▸ valid
  | system op b => obtain ⟨env,step⟩ := taken; exact transferOp_sound valid step
  | frame writes observed =>
    have kept := retained_sound valid taken.1
    cases observed with
    | none => exact kept
    | some f => exact insert_sound kept (taken.2 f rfl)
  | unknown => exact fun _ member => by cases member

private def outgoing (block : Block) : List (Nat × Effect) :=
  match block.2 with
  | .jump target => [(target, .unchanged)]
  | .branch yes no => [(yes, .unchanged), (no, .unchanged)]
  | .prim (.inl (.system op)) yes no =>
    match checkOp op block.1.1.1 with
    | some arms =>
      ((arms.1.map fun _ => (yes, .system op true)).toList ++
       (arms.2.map fun _ => (no, .system op false)).toList)
    | none => []
  | .call cut _ yes no => [(yes, .frame (List.range cut.1.1)), (no, .frame (List.range cut.1.1))]
  | .prim _ yes no | .fork _ _ _ yes no => [(yes, .unknown), (no, .unknown)]
  | .tail _ | .ret _ => []

abbrev Graph := Array (List (Nat × Effect))

def graph (f : Proc Standard.Ctx Standard.Op Standard.Cut) : Graph := f.blocks.toArray.map outgoing

private theorem system_outcome (ctx : Standard.Ctx) (checked : checkOp op ctx.1.1 = some arms)
    (rep : Rep territory ctx.1.1 x) (ran : exec op x env = some (b, y)) :
    (pick (yes,no) b, Effect.system op b) ∈ outgoing (ctx, .prim (.inl (.system op)) yes no) := by
  obtain ⟨b',y',u,raw,arm,_⟩ := primitive_sound rep op env checked
  cases Option.some.inj (ran.symm.trans raw)
  cases b <;> simp [pick] at arm <;> simp [outgoing, checked, arm, pick]

private def transfer (used : Nat → Arg → Bool) (graph : Graph) (pc : Nat) (facts : Facts) : List (Nat × Facts) :=
  (graph[pc]?.getD []).map fun (dst, effect) => (dst, (effect.transfer used facts).take factLimit)

def Step (graph : Graph) (pc : Nat) (x : State) (dst : Nat) (y : State) : Prop :=
  ∃ effect, (dst, effect) ∈ graph[pc]?.getD [] ∧ effect.permits x y

/-- A raw execution from a represented block state follows an edge in the
analysis, even when the same label receives success and failure outcomes. -/
theorem system_step {f : Proc Standard.Ctx Standard.Op Standard.Cut}
    (atPC : f.blocks[pc]? = some (ctx, .prim (.inl (.system op)) yes no))
    (checked : checkOp op ctx.1.1 = some arms) (rep : Rep territory ctx.1.1 x)
    (ran : exec op x env = some (b, y)) : Step (graph f) pc x (pick (yes,no) b) y := by
  refine ⟨.system op b, ?_, env, ran⟩
  simpa [graph, Array.getElem?_map, atPC] using system_outcome ctx checked rep ran (yes := yes) (no := no)

/-- The callee can return arbitrary words and owners in its assigned prefix.
Its exit representation preserves the number of rows, so each caller row is
restored at its original index on either return arm. -/
theorem call_step {f : Proc Standard.Ctx Standard.Op Standard.Cut} {tk : Publish.Ticket bits}
    (atPC : f.blocks[pc]? = some (ctx, .call cut callee yes no))
    (split : (Standard.runtime cap tk).split cut x = some (args,frame))
    (joined : (Standard.runtime cap tk).join cut returned frame = some y)
    (enter : Rep d t args.1.1) (leave : Rep d u returned.1.1) :
    Step (graph f) pc x.1.1 (pick (yes,no) b) y.1.1 := by
  refine ⟨.frame (List.range cut.1.1), ?_, (CallEffects.fromCall
    (Constants.checkedCall (callee := callee) (yes := yes) (no := no) (b := b) split joined enter leave)).frame, by simp⟩
  cases b <;> simp [graph, Array.getElem?_map, atPC, outgoing, pick]

/-- Only promote facts for accesses that can consume them in this procedure. -/
private def accesses (graph : Graph) : _root_.Std.HashSet (Nat × Arg) := Id.run do
  let mut seen : _root_.Std.HashSet (Nat × Arg) := {}
  for edges in graph do
    for (_, effect) in edges do
      match effect with
      | .system (.load _ s i) true | .system (.store s i _) true
      | .frame _ (some (.access s i _)) => seen := seen.insert (s,i)
      | _ => pure ()
  return seen

def solve (graph : Graph) (entry : Facts) :=
  let seen := accesses graph
  forward graph.size entry join (transfer (fun s i => seen.contains (s,i)) graph)

/-- Every reachable guard admitted by the fixed point is in bounds, including
on every trip around a loop and after every possible call result. -/
theorem inBounds_on_visit {graph : Graph} (solved : solve graph entry = some a)
    (initialOK : Holds entry startState) (trace : Visit (Step graph) startState pc x)
    (atBlock : (a[pc]?).join = some facts) (admitted : proves facts s i last = true) :
    InBounds x s i last := by
  obtain ⟨found, atPC, valid⟩ := facts_on_visit solved initialOK
    (fun equal valid => beq_iff_eq.mp equal ▸ join_right valid)
    (fun {pc old x dst y} valid ⟨effect, mem, taken⟩ =>
      ⟨(effect.transfer _ old).take factLimit, List.mem_map.mpr ⟨(dst,effect), mem, rfl⟩,
       fun f h => effect.sound valid taken f (List.mem_of_mem_take h)⟩)
    trace
  obtain rfl := Option.some.inj (atPC.symm.trans atBlock)
  exact proves_inBounds admitted valid

def access : Instr Standard.Op Standard.Cut → Option (Nat × Arg)
  | .prim (.inl (.system (.load _ s i))) .. | .prim (.inl (.system (.store s i _))) .. => some (s, i)
  | _ => none

/-- True at exactly the labels where this analysis proves the access guard
redundant. A missing solution retains every guard in the procedure. -/
def analyze (f : Proc Standard.Ctx Standard.Op Standard.Cut) : Array Bool :=
  match solve (graph f) [] with
  | none => Array.replicate f.blocks.length false
  | some solution => f.blocks.toArray.mapIdx fun pc block =>
    (solution[pc]?).join.any fun facts => (access block.2).any fun (s, i) => proves facts s i

/-- The decision consumed by the native renderer implies the concrete bound
on every modeled visit to this exact instruction. -/
theorem analyze_sound {f : Proc Standard.Ctx Standard.Op Standard.Cut}
    (trace : Visit (Step (graph f)) startState pc x) (atPC : f.blocks[pc]? = some (ctx, ins))
    (accessed : access ins = some (s,i)) (elided : (analyze f)[pc]? = some true) : InBounds x s i := by
  unfold analyze at elided
  cases solved : solve (graph f) [] with
  | none => simp [solved, Array.getElem?_replicate] at elided
  | some table =>
    simp only [solved, Array.getElem?_mapIdx, List.getElem?_toArray, atPC, Option.map_some,
      Option.some.injEq] at elided
    have elided : (table[pc]?).join.any (fun facts => (access ins).any fun (s, i) => proves facts s i) = true :=
      Option.some.inj elided
    rw [accessed] at elided
    cases atBlock : (table[pc]?).join with
    | none => rw [atBlock] at elided; contradiction
    | some facts => exact inBounds_on_visit solved (fun _ h => by cases h) trace atBlock (by rwa [atBlock] at elided)

end Vive.Analysis.Bounds


