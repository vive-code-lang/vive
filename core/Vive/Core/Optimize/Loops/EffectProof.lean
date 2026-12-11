-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Backing
import Vive.Memory.Spans
import Vive.Core.Reference.Machine

namespace Vive.Core.Loops

/-- The preflight effect used by planning corresponds to the original frame,
    stack and memory, including when the callee's refusal targets the same PC. -/
theorem EffectPlan.windowPreflight (effects : EffectPlan) (graph : Checked)
    (policy : RunPolicy) (f : Reference.Machine.Frame) (stack mem)
    (site : f.proc.code[f.pc]? = some (.step (.call name types args (w :: ws)) yes no))
    (refused : Reference.prepareCall f.slots args (w :: ws) = .ok none) :
    effects.onEdge f.proc f.pc .preflight = {} ∧
      Reference.Machine.advance graph policy f stack mem =
        .ok (.next {f with pc := no} stack mem) := by
  constructor
  · rw [EffectPlan.onEdge, site]
    rfl
  · simp [Reference.Machine.advance, site, refused, bind, Except.bind, pure, Except.pure]

/-- The interval test accounts for the complete access widths. When the
    backing is common, no valid pair of offsets can designate the same cell. -/
theorem Backing.apart_offsets {a b : Backing} (proved : a.apart b = true)
    (leftStart : a.offset = some x) (leftSize : a.size = some n)
    (rightStart : b.offset = some y) (rightSize : b.size = some m)
    (inLeft : i < n) (inRight : j < m) : x+i ≠ y+j := by
  simp [Backing.apart, leftStart, leftSize, rightStart, rightSize] at proved
  have apart : ((n = 0 ∨ m = 0) ∨ decide (x+n ≤ y) = true) ∨ decide (y+m ≤ x) = true := proved.2
  simp only [decide_eq_true_eq] at apart
  omega

namespace SplitHistory
open Memory

@[simp] theorem contains_intersect (s t : SplitHistory) (pc : Nat) (side : Bool) :
    (s.intersect t).contains pc side = (s.contains pc side && t.contains pc side) := by
  unfold intersect
  split
  · rename_i h
    subst t
    simp
  · cases side <;> simp [contains,Nat.testBit_and]

@[simp] theorem contains_inherit (s : SplitHistory) (pc site : Nat) (side branch : Bool) :
    (s.inherit pc side).contains site branch =
      (s.contains site branch || (pc == site && side == branch)) := by
  by_cases same : pc = site <;> cases side <;> cases branch <;>
    simp [inherit,contains,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,same]

/-- One pair of spans describes the most recent cut at each call site. -/
structure Cuts where
  region : Nat → Bool → Span
  separated : ∀ site, (region site false).disjoint (region site true)

def Cuts.renew (c : Cuts) (site : Nat) (regions : Bool → Span)
    (sep : (regions false).disjoint (regions true)) : Cuts where
  region next := if next = site then regions else c.region next
  separated next := by
    by_cases h : next = site
    · simpa [h] using sep
    · simpa [h] using c.separated next

def Holds (tags : SplitHistory) (c : Cuts) (span : Span) : Prop :=
  ∀ site side, tags.contains site side → span.within (c.region site side)

def Fresh (tags : SplitHistory) (pc : Nat) : Prop :=
  ∀ side, tags.contains pc side = false

variable {tags other : SplitHistory} {cuts : Cuts} {parent span : Span}
variable {pair : Bool → Span} {sep : (pair false).disjoint (pair true)} {pc : Nat}

theorem window (s : Holds tags cuts parent) (inside : span.within parent) : Holds tags cuts span := by
  intro site side h
  have above := s site side h
  unfold Span.within at *
  omega

theorem merge (h : Holds tags cuts span ∨ Holds other cuts span) : Holds (intersect tags other) cuts span := by
  intro site side used
  rw [contains_intersect,Bool.and_eq_true] at used
  cases h with
  | inl h => exact h site side used.1
  | inr h => exact h site side used.2

theorem renewed (h : Holds tags cuts span) (fresh : tags.Fresh pc) : Holds tags (cuts.renew pc pair sep) span := by
  intro site side used
  by_cases same : site = pc
  · subst site
    rw [fresh] at used
    contradiction
  · simpa [Cuts.renew,same] using h site side used

theorem inherited (h : Holds tags cuts parent) (fresh : tags.Fresh pc) (inside : (pair side).within parent) :
    Holds (inherit tags pc side) (cuts.renew pc pair sep) (pair side) := by
  intro site branch used
  simp only [contains_inherit,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at used
  cases used with
  | inl keep => exact window (renewed h fresh) inside site branch keep
  | inr issued =>
    obtain ⟨rfl,rfl⟩ := issued
    simp [Cuts.renew,Span.within]

private theorem sharedBit {x y : Nat} (match_ : x &&& y != 0) :
    ∃ i, x.testBit i ∧ y.testBit i := by
  by_cases absent : ∃ i, x.testBit i ∧ y.testBit i
  · exact absent
  have zero : x &&& y = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    have miss : ¬ (x.testBit i ∧ y.testBit i) := fun h => absent ⟨i,h⟩
    cases a : x.testBit i <;> cases b : y.testBit i <;> simp [Nat.testBit_and,a,b] at *
  simp [zero] at match_

theorem apart_sound (hl : Holds tags cuts a) (hr : Holds other cuts b)
    (test : apart tags other) : a.disjoint b := by
  rcases Bool.or_eq_true_iff.mp test with low | high
  · obtain ⟨site,h1,h2⟩ := sharedBit low
    exact Span.disjoint_subspans (cuts.separated site) (hl site false h1) (hr site true h2)
  · obtain ⟨site,h1,h2⟩ := sharedBit high
    have reversed := Span.disjoint_subspans (cuts.separated site) (hr site false h2) (hl site true h1)
    unfold Span.disjoint at *
    omega

end SplitHistory

end Vive.Core.Loops
