-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Contents

/-! Track the refinements of every occupied register, including those marked possibly live at a join. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

def Values (rs : List Record) (params : Array Slot) (s : Slots) :=
  ∀ (i : Nat) formal, params[i]? = some formal → ∀ v, s[i]! = some v → Valid rs formal.ty v

theorem Values.get {g : Env} (h : Values g.records g.slots s) (bound : i < g.slots.size) (got : s[i]! = some v) :
    Valid g.records (g.ty i) v := by
  have ok := h _ _ (getElem?_pos g.slots i bound) _ got
  simpa [Env.ty,Env.slot,bound] using ok

theorem Values.read {g : Env} (h : Values g.records g.slots s) (ty : g.ty i = .integer d) (domain : Representable d.storage)
    (bound : i < g.slots.size) (read : readInteger s (.reg i) = .ok w) : d.storage.contains (d.storage.rep.decode w) := by
  obtain ⟨v,hit,_⟩ := Result.bind_ok read
  change liveAt s i = .ok v at hit
  have got := slot_value hit
  have value := h.get bound got
  rw [ty] at value
  obtain ⟨n,ok,transport⟩ := value.value.integer domain
  rw [←read_carrier transport.carrier got read,IntRep.decode_intWord d.storage.rep n (range_of_contains domain ok)]
  exact ok

theorem Values.setSlot {g : Env} (old : Values g.records g.slots s)
    (ok : ∀ v, value = some v → Valid g.records (g.ty i) v) : Values g.records g.slots (s.set! i value) := by
  intro j formal found v seen
  simp only [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds] at seen
  split at seen
  · split at seen <;> try contradiction
    subst j
    have have_ := ok v seen
    simpa [Env.ty,Env.slot,found] using have_
  exact old _ _ found _ (by rwa [CallInventory.value_eq_join])

theorem Values.put {g : Env} (old : Values g.records g.slots s) (good : Valid g.records (g.ty i) v) :
    Values g.records g.slots (s.set! i (some v)) := old.setSlot (fun _ eq => Option.some.inj eq ▸ good)

theorem Values.clear {g : Env} (old : Values g.records g.slots s) (i : Nat) :
    Values g.records g.slots (s.set! i none) := old.setSlot (by intros; contradiction)

end ViveProofs.Execution.Domains
