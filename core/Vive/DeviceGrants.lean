import Vive.Reactor
import Vive.Memory.Placement

/-!
An adapter publishes a new exclusive device write only while its range is available.
Byte grants and receipt tags have different lifetimes. Both are projected from the
existing reactor table; there is no second ledger to keep in sync.
-/
namespace Vive.DeviceGrants

open Vive.Memory (Layout Loan Span Placement)
open Vive.Reactor (Table Waiting)
open Vive.Arena (Key)

private def slotSpan (entry : Arena.Slot top Span) (w : Waiting) : Option Span :=
  match entry with
  | .live _ s => if Reactor.wants (some w) .target then some s else none
  | _ => none

def outstanding (t : Table n top) (i : Fin n) : Option Span :=
  slotSpan (t.registry i) (t.waiting i)

private def exclusive (s : Span) : Loan := ⟨s, .write⟩

/-- Generic admission for a finite set of loans. Overlapping shared reads are allowed.
A single-shot read into caller memory asks for an exclusive write loan. -/
def canGrant (sizes : Layout) (held : Fin n → Option Loan) (request : Loan) : Bool :=
  decide (request.span.fits sizes ∧ ∀ i, (held i).all (fun l => decide (request.compatible l)) = true)

def admit? (sizes : Layout) (t : Table n top) (i : Fin n) (s : Span) :
    Option (Key n top × Table n top) :=
  if canGrant sizes (fun j => (outstanding t j).map exclusive) (exclusive s) then
    Reactor.admit? t i s
  else none

structure Valid (sizes : Layout) (t : Table n top) : Prop where
  backed : ∀ i s, outstanding t i = some s → s.fits sizes
  apart : ∀ i j a b, i ≠ j → outstanding t i = some a → outstanding t j = some b → a.disjoint b

private theorem admit_slots {t next : Table n top} {k : Key n top} {i : Fin n} {s : Span}
    (ok : Reactor.admit? t i s = some (k, next)) (j : Fin n) :
    outstanding next j = if j = i then some s else outstanding t j := by
  cases old : t.registry i <;> simp [Reactor.admit?, old] at ok
  obtain ⟨rfl, rfl⟩ := ok
  change slotSpan (Arena.step .retire t.registry (i, .insert s) j)
    (if j = i then .target else t.waiting j) = _
  by_cases same : j = i
  · subst j; simp [Arena.step, old, slotSpan, Reactor.wants]
  · simp [Arena.step, same, outstanding]

/-- Cancellation publication preserves every DMA grant, including the target's own. -/
theorem cancel_slots {t next : Table n top} {k : Key n top}
    (ok : Reactor.cancel? t k = some next) (j : Fin n) :
    outstanding next j = outstanding t j := by
  cases present : Arena.lookup t.registry k <;> simp [Reactor.cancel?, present] at ok
  obtain ⟨wait, rfl⟩ := ok
  change slotSpan (t.registry j) (if j = k.slot then .both else t.waiting j) = _
  by_cases same : j = k.slot
  · subst j; simp [outstanding, wait, slotSpan, Reactor.wants]
  · simp [outstanding, same]

private theorem erased_slot {t : Table n top} {k : Key n top} {s : Span}
    (present : Arena.lookup t.registry k = some s) :
    slotSpan (Arena.step .retire t.registry (k.slot, .erase k.gen) k.slot) .target = none := by
  cases stock : t.registry k.slot <;> simp [Arena.lookup, stock] at present
  rename_i gen _
  by_cases room : gen.val < top <;> simp [Arena.step, stock, present.1, Arena.advance, room, slotSpan]

/-- A target receipt clears exactly its byte grant. A cancel receipt leaves every
grant unchanged, including when that packet is the last receipt for its tag slot. -/
theorem receipt_slots {t next : Table n top} {w : Io.Wire} {r : Reactor.Route n top}
    {effect : Reactor.Effect} (routed : Reactor.route? t w = some r)
    (accepted : Reactor.deliver? t w = some (effect, next)) (j : Fin n) :
    outstanding next j =
      if j = r.key.slot ∧ Reactor.kind r.packet = .target then none else outstanding t j := by
  have present := (Reactor.route_facts routed).2.1
  have handled := (Reactor.route_facts routed).2.2.2
  rcases r with ⟨k, s, packet, ⟨remaining, result⟩⟩
  simp only at present handled ⊢
  simp [Reactor.deliver?, routed] at accepted
  rw [← accepted.2]
  cases remaining with
  | some wait =>
    change slotSpan (t.registry j) (if j = k.slot then wait else t.waiting j) = _
    by_cases here : j = k.slot
    · subst j
      cases old : t.waiting k.slot <;> cases packet <;> simp [old, Reactor.handle] at handled <;>
        obtain ⟨rfl, rfl⟩ := handled <;> cases stock : t.registry k.slot <;>
        simp [outstanding, old, stock, slotSpan, Reactor.wants, Reactor.kind]
    · simp [here, outstanding]
  | none =>
    change slotSpan (Arena.step .retire t.registry (k.slot, .erase k.gen) j)
      (if j = k.slot then .target else t.waiting j) = _
    by_cases here : j = k.slot
    · subst j; simp only [↓reduceIte, erased_slot present, true_and]
      cases old : t.waiting k.slot <;> cases packet <;> simp [old, Reactor.handle] at handled <;>
        cases handled <;> cases stock : t.registry k.slot <;>
        simp [outstanding, old, stock, slotSpan, Reactor.wants, Reactor.kind]
    · simp [here, outstanding, Arena.step]

private theorem symm_disjoint {a b : Span} (sep : a.disjoint b) : b.disjoint a :=
  Memory.Span.disjoint_iff.mpr (fun _ _ hi hj => Ne.symm (Memory.Span.disjoint_addr_ne sep hj hi))

theorem admit_valid {sizes : Layout} {t next : Table n top} {k : Key n top} {i : Fin n}
    {s : Span} (h : Valid sizes t) (adm : admit? sizes t i s = some (k, next)) : Valid sizes next := by
  unfold admit? at adm
  split at adm
  next granted =>
    simp only [canGrant, decide_eq_true_eq] at granted
    have sep {j old} (active : outstanding t j = some old) : s.disjoint old := by
      simpa [active, exclusive, Memory.Loan.compatible] using granted.2 j
    constructor
    · intro j fresh hj
      rw [admit_slots adm] at hj
      split at hj
      · cases hj; exact granted.1
      · exact h.backed _ _ hj
    · intro l r a b diff left right
      rw [admit_slots adm] at left right
      by_cases hl : l = i
      · have hr : r ≠ i := fun eq => diff (hl.trans eq.symm)
        simp only [if_pos hl, Option.some.injEq] at left
        rw [if_neg hr] at right
        exact left ▸ sep right
      · rw [if_neg hl] at left
        by_cases hr : r = i
        · simp only [if_pos hr, Option.some.injEq] at right
          exact right ▸ symm_disjoint (sep left)
        · rw [if_neg hr] at right
          exact h.apart _ _ _ _ diff left right
  next => cases adm

theorem reject_overlap {sizes : Layout} {t : Table n top} {s held : Span} {i j : Fin n}
    (active : outstanding t j = some held) (overlap : ¬ s.disjoint held) :
    admit? sizes t i s = none := by
  unfold admit?; split
  next h =>
    simp only [canGrant, decide_eq_true_eq] at h
    exact False.elim (overlap (by simpa [active, exclusive, Memory.Loan.compatible] using h.2 j))
  next => rfl

private theorem valid_of_subset {sizes : Layout} {t next : Table n top} (h : Valid sizes t)
    (subset : ∀ i s, outstanding next i = some s → outstanding t i = some s) : Valid sizes next :=
  ⟨fun i s hs => h.backed i s (subset i s hs),
   fun i j a b ne ha hb => h.apart i j a b ne (subset i a ha) (subset j b hb)⟩

def step (sizes : Layout) (t : Table n top) : Reactor.Event n top → Table n top
  | .admit i s => ((admit? sizes t i s).map Prod.snd).getD t
  | .cancel k => Reactor.step t (.cancel k)
  | .completion w => Reactor.step t (.completion w)

theorem step_valid {sizes : Layout} {t : Table n top} (h : Valid sizes t) (e : Reactor.Event n top) :
    Valid sizes (step sizes t e) := by
  cases e with
  | admit i s =>
    cases hd : admit? sizes t i s with
    | none => simpa [step, hd] using h
    | some pair =>
      obtain ⟨k, next⟩ := pair
      simpa [step, hd] using admit_valid h hd
  | cancel k =>
    cases hc : Reactor.cancel? t k with
    | none => simpa [step, Reactor.step, hc] using h
    | some next =>
      simpa [step, Reactor.step, hc] using valid_of_subset h
        (fun i s (hs : outstanding next i = some s) => (cancel_slots hc i) ▸ hs)
  | completion w =>
    cases hr : Reactor.route? t w with
    | none => simpa [step, Reactor.step, Reactor.deliver?, hr] using h
    | some r =>
      cases hd : Reactor.deliver? t w with
      | none => simpa [step, Reactor.step, hd] using h
      | some pair =>
        obtain ⟨effect, next⟩ := pair
        simp [step, Reactor.step, hd]
        apply valid_of_subset h
        intro i s hs
        rw [receipt_slots hr hd] at hs
        split at hs <;> simp_all

def run (sizes : Layout) (t : Table n top) (events : List (Reactor.Event n top)) : Table n top :=
  events.foldl (step sizes) t

theorem history_valid {sizes : Layout} {t : Table n top} (h : Valid sizes t)
    (events : List (Reactor.Event n top)) : Valid sizes (run sizes t events) := by
  induction events generalizing t with
  | nil => exact h
  | cons head tail ih => exact ih (step_valid h head)

theorem empty_valid {t : Table n top} (h : Reactor.empty? n top = some t) (sizes : Layout) :
    Valid sizes t := by
  unfold Reactor.empty? at h; split at h <;> simp_all
  subst t
  constructor <;> simp [outstanding, slotSpan]

/-- The table grant names exactly the pointer in a modeled single-request raw driver
at the reactor's dispatch boundaries. A posted but undelivered receipt conservatively
retains the table grant until delivery. -/
theorem outstanding_eq_device {t : Table n top} {k : Key n top} {s : Span} {raw : Io.Raw}
    (live : Arena.lookup t.registry k = some s)
    (driver : Io.Models (Reactor.tags k) s (t.waiting k.slot).phase raw) :
    outstanding t k.slot = raw.device := by
  rw [driver.2.1]
  cases stock : t.registry k.slot <;> simp [Arena.lookup, stock] at live
  obtain ⟨_, rfl⟩ := live
  cases state : t.waiting k.slot <;> simp [outstanding, stock, slotSpan, Reactor.wants, state] <;> rfl

/-- Two requests cannot write the same bounded machine byte. The mapping must
represent the actual backing bytes, including aliases introduced by page mapping or
DMA remapping. Hardware synchronization and truthful driver receipts are adapter
obligations. The reactor uses spans measured in bytes. -/
theorem Valid.dma_bytes_ne {p : Placement} {t : Table n top} (safe : Valid p.sizes t)
    (physical : p.valid) (bytes : p.cellBytes = 1) {bits : Nat} (space : p.addressSpace ≤ 2^bits)
    {i j : Fin n} {a b : Span} (diff : i ≠ j) (left : outstanding t i = some a)
    (right : outstanding t j = some b) {x y : Nat} (hx : x < a.len) (hy : y < b.len) :
    BitVec.ofNat bits (p.byte (a.addr x) 0) ≠ BitVec.ofNat bits (p.byte (b.addr y) 0) :=
  Memory.Placement.word_bytes_ne physical space (safe.apart i j a b diff left right)
    (safe.backed i a left) (safe.backed j b right) hx hy (by omega) (by omega)

namespace Examples

private def whole : Span := ⟨0, 0, 8⟩
private def overlap : Span := ⟨0, 1, 2⟩

private def targetFirst : Option (List Bool) := do
  let start ← Reactor.empty? 3 2
  let (left, right) ← whole.split? 4
  let (a, t) ← admit? #[8] start 0 left
  let (_, t) ← admit? #[8] t 1 right
  let refused := (admit? #[8] t 2 overlap).isNone
  let t ← Reactor.cancel? t a
  let pending := (admit? #[8] t 2 overlap).isNone
  let (_, t) ← Reactor.deliver? t ⟨(Reactor.tags a).target, .read 2⟩
  let reserved := (Reactor.admit? t a.slot overlap).isNone
  let (newKey, t) ← admit? #[8] t 2 overlap
  let (_, t) ← Reactor.deliver? t ⟨(Reactor.tags a).cancel, .error 2⟩
  return [refused, pending, reserved, outstanding t newKey.slot == some overlap]

private def ackFirst : Option Bool := do
  let t ← Reactor.empty? 2 2
  let (a, t) ← admit? #[8] t 0 whole
  let t ← Reactor.cancel? t a
  let (_, t) ← Reactor.deliver? t ⟨(Reactor.tags a).cancel, .read 0⟩
  let stillHeld := (admit? #[8] t 1 overlap).isNone
  let (_, t) ← Reactor.deliver? t ⟨(Reactor.tags a).target, .error 125⟩
  let (_, _) ← admit? #[8] t 1 overlap
  return stillHeld

example : targetFirst = some [true, true, true, true] := by decide
example : ackFirst = some true := by decide

-- A raw reactor accepts overlapping ranges under two distinct tags.
example : (do
    let start ← Reactor.empty? 2 2
    let (k, t) ← Reactor.admit? start 0 whole
    let (j, t) ← Reactor.admit? t 1 overlap
    return outstanding t k.slot == some whole && outstanding t j.slot == some overlap) = some true := by
  decide

end Examples

end Vive.DeviceGrants
