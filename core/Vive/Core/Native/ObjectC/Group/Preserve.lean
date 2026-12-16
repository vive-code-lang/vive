-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Protection

namespace Vive.Core.Native.ObjectC.Group
open Locals (after)

/-- Active local pointers respect the set of homes proposed for their slot. -/
def Known (t : Plan) (pc : Nat) (c : Machine.Cells) :=
  ∀ i p, c[i]?.join = some (.loan p) → needs t pc i → p.depth = 0 → allows t i p.slot

theorem Known.entry : Known t 0 c := fun _ _ _ read _ => .inl (by simp [possible,read])

def Held (parent : Nat → Prop) (t : Plan) (pc : Nat) (ctx : Machine.Scope) (c : Machine.Cells) (outer : List Machine.Cells) :=
  Locals.Frozen parent (needs t pc) ctx c outer (guards t pc) ∧ Known t pc c

theorem focusBound (bound : Locals.Bound parent ctx c outer pins p)
    (ok : p.depth = 0 → allows t i p.slot) : Locals.Bound parent ctx c outer (focus t i pins) p := by
  obtain ⟨anchor,at_⟩ := bound
  refine ⟨?_,at_⟩
  cases p with
  | mk slot off data depth len =>
    change Locals.Anchor parent ctx pins outer depth slot data at anchor
    cases anchor with
    | here ty keep => exact .here ty (focus_mem.mpr ⟨keep,ok rfl⟩)
    | inherited src sent => exact .inherited src sent

theorem advance (h : Locals.Frozen parent (needs tab pc) ctx c outer pins)
    (keep : carries tab pc dst pins (grant == some ·)) (created : Locals.Signal parent ctx c outer pins grant)
    (known : Known tab dst c) : Held parent tab dst ctx c outer := by
  refine ⟨?_,known⟩
  intro i p hit
  obtain ⟨kind,old⟩ := h i p hit
  refine ⟨kind,fun read => ?_⟩
  obtain ⟨sub,source⟩ := keep i read
  have at_ := source.elim old fun made => (created i (beq_iff_eq.mp made) p hit).2
  exact (focusBound at_ (known i p hit read)).retain sub (fun _ _ => rfl)

theorem carry (h : Locals.Frozen parent (needs tab pc) ctx c outer pins)
    (keep : carries tab pc dst pins) (known : Known tab pc c) : Held parent tab dst ctx c outer :=
  advance (grant := none) h keep (Locals.silent rfl)
    (fun i p hit read => known i p hit ((keep i read).2.resolve_right (by simp)))

theorem regained
    (bound : Locals.Bound parent ctx c outer (focus t i pins) p)
    (sub : focus t i pins ⊆ next) (same : Locals.keeps c d pins) :
    Locals.Bound parent ctx d outer next p ∧ (p.depth = 0 → allows t i p.slot) :=
  ⟨bound.retain sub (fun k h => same k (focus_sub h)),fun here => (focus_mem.mp (bound.1.direct here).2).2⟩

theorem Known.change (old : Known t pc c) (edit : Machine.Change c dst none d) : Known t pc d := by
  cases edit with
  | same => exact old
  | @set _ v dst made =>
    intro i p hit
    by_cases same : dst = i
    · subst dst
      have pos := Option.join_eq_some.mp hit
      have room := (Array.getElem?_eq_some_iff.mp pos).1
      simp only [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds] at room
      simp [room] at pos
      cases pos; cases made
    · exact old i p (by simpa [same] using hit)

theorem Known.assign (old : Known t pc c) (keep : carries t pc dst all (given == some ·))
    (ok : fitsHome t dst x y given pins) (writes : ∀ i, x ≠ some i → y ≠ some i → d[i]? = c[i]?)
    (made : Locals.Signal parent ctx d outer pins given) : Known t dst d := by
  intro i p hit live here
  by_cases wrote : i ∈ x.toList ++ y.toList ++ given.toList
  · rcases ok i wrote live with any | ⟨output,covered⟩
    · exact .inl any
    · exact covered _ ((made i output p hit).2.1.direct here).2
  · simp at wrote
    rw [writes i wrote.1 wrote.2.1] at hit
    exact old i p hit ((keep i live).2.resolve_right fun h => wrote.2.2 (beq_iff_eq.mp h)) here

theorem input_sub : inputPins t pc ctx arg ⊆ guards t pc := by
  cases arg with
  | none => simp [inputPins]
  | some i => simp only [inputPins]; split <;> first | exact focus_sub | simp

/-- A transfer reading one operand needs only that operand's homes.
    Its result gives a narrower witness for any new pointer. -/
theorem Held.select (old : Held upper t pc ctx c outer) (read : Locals.readable ctx (needs t pc) arg) :
    Locals.Frozen upper (fun i => arg = some i) ctx c outer (inputPins t pc ctx arg) := by
  intro i p hit
  obtain ⟨typed,at_⟩ := old.1 i p hit
  refine ⟨typed,fun chosen => ?_⟩
  subst arg
  simp only [inputPins,typed,↓reduceIte]
  exact focusBound (at_ (read typed)) (old.2 i p hit (read typed))

theorem selected : Locals.readable ctx (fun i => arg = some i) arg := by cases arg <;> simp [Locals.readable]

theorem widenSignal (h : Locals.Signal parent ctx c outer (after (inputPins t pc ctx arg) op ok) idx) :
    Locals.Signal parent ctx c outer (after (guards t pc) op ok) idx := by
  have sub : after (inputPins t pc ctx arg) op ok ⊆ after (guards t pc) op ok := by
    unfold after; split
    · intro k hit
      exact List.mem_append.mpr ((List.mem_append.mp hit).imp_right fun h => input_sub h)
    · exact input_sub
  intro i made p hit
  obtain ⟨ty,bound⟩ := h i made p hit
  exact ⟨ty,bound.retain sub (fun _ _ => rfl)⟩

/-- Apply the same deterministic transfer with each live pointer in
    turn. Each witness concerns the same physical output cells. -/
theorem Known.checked (h : ∀ i, needs t pc i →
    Locals.Frozen parent (fun j => some i = some j) ctx d outer (inputPins t pc ctx (some i))) : Known t pc d := by
  intro i p hit live here
  obtain ⟨ty,bound⟩ := h i live i p hit
  have mem := ((bound rfl).1.direct here).2
  simp only [inputPins,ty,↓reduceIte] at mem
  exact (focus_mem.mp mem).2

end Vive.Core.Native.ObjectC.Group
