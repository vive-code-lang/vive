-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Storage

namespace Vive.Core.Native.ObjectC.Machine
open Reference Reference.ObjectCodec
open C.Objects.Machine (Datum Bases)

/-- Argument representation in C parameter order, including vacant outputs. A borrowed
    slice starts at offset zero in the region reserved for its parameter. -/
def physical (i : Nat) : Value → Option Datum
  | .record xs => (xs.mapM ObjectCodec.raw?).map fun bs => .array (bs.map Datum.number)
  | .byteView v => v.region.stored?.map fun r => .descriptor ⟨r,v.start.toUInt64,v.length.toUInt64⟩
  | .reference _ => some (.descriptor ⟨i,0,1⟩)
  | .slice _ start stop => some (.descriptor ⟨i,0,(stop-start).toUInt64⟩)
  | v => (ObjectCodec.raw? v).map Datum.number

def arguments (s : Slots) : Cells := s.mapIdx fun i x => x.bind (physical i)

private theorem WordFields.physical (h : WordFields vs ds) :
    ∃ bs, vs.mapM ObjectCodec.raw? = some bs ∧ bs.map Datum.number = ds := by
  induction h with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons v _ ih =>
    obtain ⟨bs,raw,eq⟩ := ih
    exact ⟨_ :: bs,by rw [List.mapM_cons,v.raw,raw]; rfl,by simp [eq]⟩

theorem Holds.physical (h : Holds as base m k v x) (flat : k.passes i) : Machine.physical i v = some x := by
  cases h with
  | «section» | sectionEmpty | packed | loan | slice | empty | incoming => contradiction
  | @external d idx _ xs live origin start len fields =>
    have same := eq_of_beq flat
    cases d
    simp [Machine.physical, ←show xs.size = xs.stop-xs.start from rfl,←len,same,←origin,←start]
  | @element d _ _ _ _ protectedRegion region one fit fields start =>
    obtain ⟨idx,off⟩ := start i (eq_of_beq flat)
    cases d
    simp [Machine.physical,← idx,← off,← one]
  | words fields _ =>
    obtain ⟨_,raw,rfl⟩ := fields.physical
    simp [Machine.physical,raw]
  | number bits _ => cases bits <;> rfl
  | @view d _ ok => cases d; simp [Machine.physical,logical,ByteRegion.stored?]

/-- This premise concerns input values and their allocations only. -/
def Backed (ctx : Scope) (base : Bases) (m : Memory) (s : Slots) : Prop :=
  ∀ {i : Nat} {v}, s[i]? = some (some v) → ∃ d, Holds ctx.alignments base m (ctx.kind i) v d

theorem Backed.store (ok : Backed ctx base m s) (flat : ctx.passable s.size) : InitialCells s.size ctx base m s (arguments s) := by
  refine ⟨rfl,by simp [arguments],Nat.le_refl _,?_⟩
  intro i v _ hit
  obtain ⟨d,h⟩ := ok hit
  have kind := flat i (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hit).1)
  exact ⟨d,by simp [arguments,hit,h.physical kind],h⟩

theorem Store.physical {i : Nat} (st : Match ctx base m s c) (hit : s[i]? = some (some v)) (flat : (ctx.kind i).passes i) :
    c[i]?.join = Machine.physical i v := by
  have present : i < ctx.vars.length := Scope.visible (fun e => by simp [e,Kind.passes,Kind.flat] at flat)
  obtain ⟨_,loc,h⟩ := st.has present hit
  rw [h.physical flat,loc]
  rfl

end Vive.Core.Native.ObjectC.Machine
