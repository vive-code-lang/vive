-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Scalar
import Vive.Core.Reference.Typing.Scalar
import ViveProofs.Arithmetic.Evaluation

/-! Refinements of the physical integer and Boolean constructors, at a source type with a representable interval. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

def refined : Ty → Bool
  | .integer _ | .boolean => true
  | _ => false

/-- An encoded mathematical integer in its declared interval, or
    an exact zero/one for Boolean values. -/
def Denotes : Ty → Value → Prop
  | .integer d, v => Representable d → ∃ x, d.contains x ∧ v = integerValue d (intWord x)
  | .boolean, v => v = .word 0 ∨ v = .word 1
  | _, _ => True

theorem Denotes.plain (h : ¬refined t) : Denotes t v := by
  cases t <;> first | contradiction | trivial

theorem Denotes.integer (h : Denotes (.integer d) v) (domain : Representable d) :
    ∃ x, d.contains x ∧ ObjectCodec.Scalar (.integer d) v (intWord x) := by
  obtain ⟨x,ok,rfl⟩ := h domain
  have range := range_of_contains domain ok
  exact ⟨x,ok,.int rfl range.1 range.2 ok⟩

theorem Denotes.boolean (h : Denotes .boolean v) : ∃ w, w ≤ 1 ∧ ObjectCodec.Scalar .boolean v w := by
  rcases h with rfl|rfl <;> exact ⟨_,by decide,.boolean (by decide)⟩

private theorem present {s : Slots} {i : Nat} (got : s[i]! = some v) : liveAt s i = .ok v := by
  simp only [liveAt,←CallInventory.value_eq_join,got]

theorem slot_value {s : Slots} {i : Nat} (read : liveAt s i = .ok v) : s[i]! = some v := by
  simp only [liveAt,←CallInventory.value_eq_join] at read
  cases eq : s[i]! <;> rw [eq] at read <;> cases read; rfl

theorem read_carrier (carried : ObjectCodec.Carrier v w) (got : (s : Slots)[(i : Nat)]! = some v)
    (read : readInteger s (.reg i) = .ok n) : w = n := by
  cases carried <;> simp [readInteger,present got,bind,Except.bind,pure,Except.pure] at read
  all_goals first | contradiction | exact read

def Values (params : Array Slot) (s : Slots) :=
  ∀ (i : Nat) formal, params[i]? = some formal → ∀ v, s[i]! = some v → Denotes formal.ty v

theorem Values.get {g : Env} (h : Values g.slots s) (bound : i < g.slots.size) (got : s[i]! = some v) :
    Denotes (g.ty i) v := by
  have ok := h _ _ (getElem?_pos g.slots i bound) _ got
  simpa [Env.ty,Env.slot,bound] using ok

theorem Values.read {g : Env} (h : Values g.slots s) (ty : g.ty i = .integer d) (domain : Representable d)
    (bound : i < g.slots.size) (read : readInteger s (.reg i) = .ok w) : d.contains (d.rep.decode w) := by
  obtain ⟨v,hit,_⟩ := Result.bind_ok read
  change liveAt s i = .ok v at hit
  have got := slot_value hit
  have value := h.get bound got
  rw [ty] at value
  obtain ⟨n,ok,transport⟩ := value.integer domain
  rw [←read_carrier transport.carrier got read,IntRep.decode_intWord d.rep n (range_of_contains domain ok)]
  exact ok

theorem Values.setSlot {g : Env} (old : Values g.slots s)
    (ok : ∀ v, value = some v → Denotes (g.ty i) v) : Values g.slots (s.set! i value) := by
  intro j formal found v seen
  simp only [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds] at seen
  split at seen
  · split at seen <;> try contradiction
    subst j
    have have_ := ok v seen
    simpa [Env.ty,Env.slot,found] using have_
  exact old _ _ found _ (by rwa [CallInventory.value_eq_join])

theorem Values.put {g : Env} (old : Values g.slots s) (good : Denotes (g.ty i) v) :
    Values g.slots (s.set! i (some v)) := old.setSlot (fun _ eq => Option.some.inj eq ▸ good)

theorem Values.clear {g : Env} (old : Values g.slots s) (i : Nat) :
    Values g.slots (s.set! i none) := old.setSlot (by intros; contradiction)

end ViveProofs.Execution.Domains
