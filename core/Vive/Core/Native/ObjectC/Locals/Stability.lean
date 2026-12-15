-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Locals.Rule
import Vive.Core.Native.ObjectC.Machine.Object

namespace Vive.Core.Native.ObjectC.Locals
open Machine (Scope Cells Change)
open C.Objects.Machine (Loan slot)
variable {passed need : Nat → Prop} {ctx : Scope} {c d : Cells} {outer : List Cells} {pins next : List Nat} {p : Loan}

inductive Home : Machine.Kind → C.Objects.Machine.Backing → Prop where
  | object : Home (.object t) (.inline data)
  | scalar (typed : stage (.scalar t) = some k) : Home (.number k) (.scalar (ObjectShape.scalar t).layout.size raw)

theorem Home.separate (h : Home ty b) : ty.points = false := by cases h <;> rfl

/-- An inherited address has a physical witness in the suspended
    caller. Field selection can change its offset or length. -/
inductive Anchor (passed : Nat → Prop) (ctx : Scope) (pins : List Nat) : List Cells → Nat → Nat → C.Objects.Machine.Backing → Prop where
  | here (home : Home (ctx.kind i) b) (keep : i ∈ pins) : Anchor passed ctx pins ls 0 i b
  | inherited {c : Cells} {i : Nat} {p : Loan} (held : c[i]?.join = some (.loan p)) (sent : passed i) :
      Anchor passed ctx pins (c::ls) (p.depth+1) p.slot p.backing

theorem Anchor.direct (h : Anchor passed ctx pins outer depth i b) (here : depth = 0) :
    Home (ctx.kind i) b ∧ i ∈ pins := by
  cases here
  cases h with | here ty keep => exact ⟨ty,keep⟩

theorem Anchor.extend (h : Anchor passed ctx pins outer depth i b) (sub : pins ⊆ next) :
    Anchor passed ctx next outer depth i b := by
  cases h with
  | here ty keep => exact .here ty (sub keep)
  | inherited ptr sent => exact .inherited ptr sent

/-- A local loan denotes an object or scalar in the current C activation
    or one of the still suspended callers. Current-frame backing
    slots appear in the set protected at this program point. -/
def Bound (passed : Nat → Prop) (ctx : Scope) (c : Cells) (outer : List Cells) (pins : List Nat) (p : Loan) :=
  Anchor passed ctx pins outer p.depth p.slot p.backing ∧
    slot c outer p.depth p.slot = some p.backing.datum

def Placed (passed : Nat → Prop) (ctx : Scope) (c : Cells) (outer : List Cells) (pins : List Nat) (i : Nat) (p : Loan) :=
  (ctx.kind i).points ∧ Bound passed ctx c outer pins p

def Signal (passed : Nat → Prop) (ctx : Scope) (c : Cells) (outer : List Cells) (pins : List Nat) (idx : Option Nat) :=
  ∀ i, idx = some i → ∀ p, c[i]?.join = some (.loan p) → Placed passed ctx c outer pins i p

/-- A physical pointer has its declared kind. Its backing must still
    agree whenever the current block or its successors can read it. -/
def Frozen (passed need : Nat → Prop) (ctx : Scope) (c : Cells) (outer : List Cells) (pins : List Nat) :=
  ∀ i p, c[i]?.join = some (.loan p) → (ctx.kind i).points ∧ (need i → Bound passed ctx c outer pins p)

theorem Frozen.active (h : Frozen passed need ctx c outer pins) (read : (ctx.kind i).points → need i)
    (hit : c[i]?.join = some (.loan p)) : Placed passed ctx c outer pins i p :=
  let ok := h i p hit
  ⟨ok.1,ok.2 (read ok.1)⟩

theorem silent (h : idx = none) : Signal passed ctx c outer pins idx := by intro _ e; rw [h] at e; cases e

def keeps (c d : Cells) (pins : List Nat) := ∀ i ∈ pins, d[i]? = c[i]?

theorem Bound.retain (h : Bound passed ctx c outer pins p) (extend : pins ⊆ next) (same : keeps c d pins) :
    Bound passed ctx d outer next p := by
  refine ⟨h.1.extend extend,?_⟩
  rw [←h.2]
  cases dep : p.depth with
  | zero => simp [slot,same _ (h.1.direct dep).2]
  | succ n => rfl

/-- A worker whose only anchors are pointer slots has no local
    backing to expose. Its outgoing address has a parent witness. -/
theorem Bound.returned {p : Loan} (parent : Frozen upper need caller c rest pins)
    (h : Bound passed ctx child (c::rest) anchors p) (inputs : ∀ i ∈ anchors, (ctx.kind i).points)
    (sent : ∀ i, passed i → (caller.kind i).points → need i) :
    Bound upper caller c rest pins {p with depth := p.depth-1} := by
  cases p with
  | mk i off b d len =>
    obtain ⟨anchor,_⟩ := h
    change Anchor passed ctx anchors (c::rest) d i b at anchor
    cases anchor with
    | here ty keep =>
      have clash := inputs _ keep
      rw [ty.separate] at clash
      cases clash
    | inherited ptr ok => exact (parent.active (sent _ ok) ptr).2

theorem Frozen.extend (h : Frozen passed need ctx c outer pins) (sub : pins ⊆ next) : Frozen passed need ctx c outer next := by
  intro i p pos
  obtain ⟨decl,ok⟩ := h i p pos
  exact ⟨decl,fun read => (ok read).retain sub (fun _ _ => rfl)⟩

theorem Signal.extend (h : Signal passed ctx c outer pins i) (sub : pins ⊆ next) : Signal passed ctx c outer next i := by
  intro j idx p pos
  obtain ⟨decl,ok⟩ := h j idx p pos
  exact ⟨decl,ok.retain sub (fun _ _ => rfl)⟩

def free (pins : List Nat) (write : Option Nat) := ∀ i ∈ pins, write ≠ some i
instance {w : Option Nat} : Decidable (free pins w) := by unfold free; infer_instance

theorem Signal.given (h : Signal passed ctx (c.set! dst (some v)) outer pins idx)
    (kind : Machine.introduced idx dst v) : Signal passed ctx (c.set! dst (some v)) outer pins (some dst) := by
  intro i eq p hit
  have same := Option.some.inj eq
  subst dst
  have pos := Option.join_eq_some.mp hit
  have room := (Array.getElem?_eq_some_iff.mp pos).1
  simp only [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds] at room
  simp [room] at pos
  cases pos
  exact h i kind p hit

theorem Frozen.update (h : Frozen passed need ctx c outer pins) (change : Change c modified introduced d)
    (ok : free pins modified) (extends_ : pins ⊆ next) (created : Signal passed ctx d outer next introduced) :
    Frozen passed need ctx d outer next := by
  cases change with
  | same => exact h.extend extends_
  | @set _ v dst made =>
    have held : keeps c (c.set! dst (some v)) pins := by
      intro i mem
      have ne : dst ≠ i := fun eq => ok i mem (congrArg some eq)
      simp [ne]
    intro i p hit
    by_cases new_ : dst = i
    · subst dst
      obtain ⟨ty,at_⟩ := created.given made i rfl p hit
      exact ⟨ty,fun _ => at_⟩
    · obtain ⟨decl,old⟩ := h i p (by simpa [new_] using hit)
      exact ⟨decl,fun read => (old read).retain extends_ held⟩

def origin : Core.Op → Option Nat
  | .borrow _ src _ | .borrowCell _ src _ | .openSlice _ src .. | .object (.reborrow _ src) => some src
  | _ => none

def operand : Core.Op → Option Nat
  | .move i _ | .exchange i .. | .octetLoad _ i .. => some i
  | .scalar _ expr => (reads expr).map Prod.fst
  | op => origin op

def readable (ctx : Scope) (need : Nat → Prop) : Option Nat → Prop
  | some i => (ctx.kind i).points → need i
  | none => True

def after (pins : List Nat) (op : Core.Op) (ok : Bool) :=
  if ok then (origin op).toList ++ pins else pins

theorem retained (old : List Nat) : old ⊆ after old op ok := by
  intro i h; unfold after; split <;> first | exact List.mem_append_right _ h | exact h

end Vive.Core.Native.ObjectC.Locals
