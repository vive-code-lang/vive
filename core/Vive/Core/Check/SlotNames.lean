-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScopedRecords

namespace Vive.Core

/- Number each name at its first declaration. Extending an open frame
    leaves the positions of earlier slots unchanged. -/
namespace Check.SlotNames

abbrev Table := Std.HashMap String Nat

def add (xs : List (String × Nat)) (t : Table) :=
  xs.foldl (fun (t : Table) (x : String × Nat) => t.insertIfNew x.1 x.2) t

def build (slots : Array Slot) : Table := add (slots.toList.map (·.name)).zipIdx {}

theorem first (xs : List (String × Nat)) (t : Table) (key : String) :
    (add xs t)[key]? = (t[key]? <|> xs.lookup key) := by
  induction xs generalizing t with
  | nil => simp [add]
  | cons x xs ih =>
    obtain ⟨k,i⟩ := x
    change (add xs (t.insertIfNew k i))[key]? = _
    rw [ih,Std.HashMap.getElem?_insertIfNew,List.lookup]
    by_cases h : k = key
    · subst k
      cases hit : t[key]? <;> simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,hit]
    · simp [h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

end Check.SlotNames

abbrev Check.SlotNames (slots : Array Slot) := {t : SlotNames.Table // t = SlotNames.build slots}

namespace Check.SlotNames

def ofSlots (slots : Array Slot) : SlotNames slots := ⟨build slots, rfl⟩

@[inline] def push (t : SlotNames slots) (s : Slot) : SlotNames (slots.push s) :=
  ⟨t.val.insertIfNew s.name slots.size, by
    simp [t.property,build,add,List.zipIdx_append]⟩

@[inline] def append (t : SlotNames slots) (rest : Array Slot) : SlotNames (slots ++ rest) :=
  ⟨add ((rest.toList.map (·.name)).zipIdx slots.size) t.val, by
    simp [t.property,build,add,List.zipIdx_append]⟩

theorem projected_modify (xs : Array Slot) (i : Nat) (f : Slot → Slot) (proj : Slot → α)
    (keep : ∀ s, proj (f s) = proj s) :
    (xs.modify i f).toList.map proj = xs.toList.map proj := by
  apply List.ext_getElem
  · simp
  · intro j h k
    simp only [List.getElem_map,Array.getElem_toList,Array.getElem_modify]
    split <;> simp [keep]

def update (t : SlotNames slots) (i : Nat) (f : Slot → Slot) (keep : ∀ s, (f s).name = s.name) :
    SlotNames (slots.modify i f) :=
  ⟨t.val, by simp only [t.property,build,projected_modify slots i f (·.name) keep]⟩

end Check.SlotNames
end Vive.Core
