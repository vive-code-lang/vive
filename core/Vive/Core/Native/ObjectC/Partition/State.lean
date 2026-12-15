-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Storage
import Vive.Core.Native.ObjectC.Partition.Rule

namespace Vive.Core.Native.ObjectC.Partition
open Reference Reference.ObjectCodec
open Machine (Scope Match Cells Packed)

def Fields (s : Slots) (fields : List Nat) (values : List Value) :=
  fields.length = values.length ∧ ∀ k i : Nat, fields[k]? = some i → ∃ v, values[k]? = some v ∧ s[i]? = some (some v)

def Discarded (ctx : Scope) (i : Nat) (v : Value) : Prop :=
  ctx.discarded i ∧ ∃ n, v = .word n

def inactive (ctx : Scope) (row : Option Layout) (s : Slots) :=
  ∀ i ∈ suffix ctx, i ∉ row.elim [] Layout.slots → ∀ v, s[i]?.join = some v → Discarded ctx i v

/-- During a partition the source owns the logical field slots.
    The corresponding C bytes reside in the *one* inline parent. -/
structure Active (ctx : Scope) (row : Layout) (s : Slots) (c : Cells) : Prop where
  shape : valid ctx row
  cleared : s[row.owner]?.join = none
  members : ∃ data values, c[row.owner]? = some (some (.inline data)) ∧ data.size = row.shape.layout.size ∧
    Packed data row.shape 0 (.record values) ∧ Fields s row.slots values

/-- An occupied slot outside the frame is an active object member
    with an exact image or a discarded word. -/
def Ready (ctx : Scope) (row : Option Layout) (s : Slots) (c : Cells) :=
  inactive ctx row s ∧ ∀ p, row = some p → Active ctx p s c

variable {ctx : Scope} {s : Slots} {c : Cells}

theorem initial (layout : VacantLocals q n) (room : s.size ≤ ctx.vars.length) :
    Ready ctx none (entrySlots q s) c := by
  refine ⟨?_,by simp⟩
  intro i hi _
  have inside := (inSuffix.mp hi).1
  rw [entry_vacant_locals layout,Array.getElem?_append_right (by omega),Array.getElem?_replicate]
  split <;> simp

/-- A physical cell or member of a partitioned object. An elided
    field is identified by its actual parent
    and member byte offset, with the logical declaration's kind. -/
inductive Location (ctx : Scope) (base : C.Objects.Machine.Bases) (m : Memory) (part : Option Layout)
    (c : Cells) (i : Nat) (v : Value) : Prop where
  | individual (hit : c[i]? = some (some u)) (value : Machine.Holds ctx.alignments base m (ctx.kind i) v u) :
      Location ctx base m part c i v
  | member (active : part = some row) (owned : ((t,off),i) ∈ (parts row.shape).zip row.slots)
      (declared : ctx.kinds[i]? = some (Locals.target t)) (hit : c[row.owner]? = some (some (.inline data)))
      (bound : off + t.layout.size ≤ data.size) (value : Packed data t off v) :
      Location ctx base m part c i v

abbrev Located (ctx : Scope) (base : C.Objects.Machine.Bases) (m : Memory) (part : Option Layout) (s : Slots) (c : Cells) :=
  ∀ (i : Nat) v, s[i]? = some (some v) → Location ctx base m part c i v

abbrev Tracked (ctx : Scope) (base : C.Objects.Machine.Bases) (m : Memory) (part : Option Layout) (s : Slots) (c : Cells) :=
  ∀ (i : Nat) v, s[i]? = some (some v) → Location ctx base m part c i v ∨ Discarded ctx i v

theorem Tracked.located (h : Tracked ctx base m part s c)
    (full : (ctx.slots.drop ctx.vars.length).all (·.placeHome.isSome)) : Located ctx base m part s c := by
  intro i v live
  rcases h i v live with hit | ⟨⟨after,unused⟩,_⟩
  · exact hit
  cases declared : ctx.slots[i]?
  · simp [declared] at unused
  rename_i slot
  have at_ : (ctx.slots.drop ctx.vars.length)[i - ctx.vars.length]? = some slot := by
    simpa [Nat.add_sub_of_le after] using declared
  have placed := List.all_eq_true.mp full slot (List.mem_of_getElem? at_)
  cases place : slot.placeHome <;> simp [declared,place] at unused placed

theorem locations (match_ : Match ctx base m s c) (ready : Ready ctx part s c) : Tracked ctx base m part s c := by
  intro i v value
  by_cases here : i < ctx.vars.length
  · obtain ⟨_,at_,item⟩ := match_.has here value
    exact .inl (.individual at_ item)
  have bound := (Array.getElem?_eq_some_iff.mp value).1
  rw [match_.width] at bound
  have hidden : i ∈ suffix ctx := inSuffix.mpr ⟨by omega,bound⟩
  by_cases mem : i ∈ part.elim [] Layout.slots
  case neg => exact .inr (ready.1 i hidden mem v (by simp [value]))
  left
  cases part with
  | none => contradiction
  | some row =>
    obtain ⟨k,slot⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨decl,_,bytes,vals,actual,size,body,fields⟩ := ready.2 row rfl
    obtain ⟨item,col,hit⟩ := fields.2 _ _ slot
    cases Option.some.inj (Option.some.inj (value.symm.trans hit))
    have index : k < (parts row.shape).length := by
      rw [decl.2.2.2.1]
      exact (List.getElem?_eq_some_iff.mp slot).1
    have row_ := getElem?_pos (parts row.shape) k index
    let child := (parts row.shape)[k]
    have child_ : (parts row.shape)[k]? = some (child.1,child.2) := row_
    obtain ⟨_,_,eq,taken,img⟩ := body.part child_
    cases eq
    cases Option.some.inj (col.symm.trans taken)
    have at_ : ((child.1,child.2),i) ∈ (parts row.shape).zip row.slots := paired.mpr ⟨k,child_,slot⟩
    have space := ((geometry decl.2.2.1).2.part (List.mem_of_getElem? child_)).2
    exact .member rfl at_ (decl.2.2.2.2.2.2 _ at_) actual (size.symm ▸ space) (by simpa only [Nat.zero_add] using img)

end Vive.Core.Native.ObjectC.Partition
