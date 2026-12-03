-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Storage

namespace Vive.Core.Native.ObjectC.Machine
open Reference Reference.ObjectCodec
open C.Objects.Machine (Datum Bases)

/-- Argument representation in C parameter order, including vacant outputs. -/
def physical : Value → Option Datum
  | .word bits => some (.number bits)
  | .octet b => some (.number b.toUInt64)
  | .fp _ b => some (.number b.toNat.toUInt64)
  | .byteView v => some (.descriptor ⟨v.region,v.start.toUInt64,v.length.toUInt64⟩)
  | _ => none

def arguments (s : Slots) : Cells := s.map (Option.bind · physical)

theorem Holds.physical (h : Holds as base m k v x) (flat : k.flat) : Machine.physical v = some x := by
  cases h with
  | packed | loan => contradiction
  | number bits _ => cases bits <;> rfl
  | @view d _ ok => cases d; simp [Machine.physical,logical]

/-- This premise concerns input values and their allocations only. -/
def Backed (ctx : Scope) (base : Bases) (m : Memory) (s : Slots) : Prop :=
  ∀ {i : Nat} {v}, s[i]? = some (some v) → ∃ d, Holds ctx.alignments base m (ctx.kind i) v d

theorem Backed.store (ok : Backed ctx base m s) (flat : ctx.passable s.size) : Store s.size ctx base m s (arguments s) := by
  refine ⟨rfl,by simp [arguments],?_⟩
  intro i v hit
  obtain ⟨d,h⟩ := ok hit
  have kind := flat i (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hit).1)
  exact ⟨d,by simp [arguments,hit,h.physical kind],h⟩

theorem Store.physical {i : Nat} (st : Store n ctx base m s c) (hit : s[i]? = some (some v)) (flat : (ctx.kind i).flat) :
    c[i]?.join = Machine.physical v := by
  obtain ⟨_,loc,h⟩ := st.has hit
  rw [h.physical flat,loc]
  rfl

end Vive.Core.Native.ObjectC.Machine
