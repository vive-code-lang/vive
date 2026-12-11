-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Std.Data.HashMap.Lemmas

/-! Read a slot by ordinal or look up the first declaration of its name.
    The operand table preserves earlier positions as the frame grows. -/
namespace Vive.Core.Check

@[inline] def requireSlot (name : String) : Option Nat → Result Nat
  | some i => .ok i
  | none => .error s!"unknown slot '{name}'"

/-- Look up a name without building an operand table for a single query. -/
def slotIndex (d : Proc) (name : String) : Result Nat :=
  let named := fun (s : Slot) => s.name == name
  requireSlot name (d.args.findIdx? named <|> (d.locals.findIdx? named).map (· + d.args.length))

theorem slotIndex_names (d : Proc) (name : String) :
    slotIndex d name = requireSlot name ((d.slots.map (·.name)).findIdx? (· == name)) := by
  simp only [slotIndex,Proc.slots,List.findIdx?_map,Function.comp_def,List.findIdx?_append]
  cases d.args.findIdx? (fun s => s.name == name) <;> rfl

theorem slotIndex_iff (d : Proc) (name : String) (i : Nat) :
    slotIndex d name = .ok i ↔ name ∈ d.slots.map (·.name) ∧ i = (d.slots.map (·.name)).idxOf name := by
  rw [slotIndex_names]
  generalize d.slots.map (·.name) = names
  by_cases h : name ∈ names
  · have found : names.findIdx? (· == name) = some (names.idxOf name) :=
      List.findIdx?_eq_some_iff_findIdx_eq.mpr ⟨List.idxOf_lt_length h,rfl⟩
    simp [requireSlot,found,h,eq_comm]
  · have missing : names.findIdx? (· == name) = none := List.idxOf?_eq_none_iff.mpr h
    simp [requireSlot,missing,h]

def slotAt (d : Proc) (i : Nat) : Slot := search d.args i
where
  search : List Slot → Nat → Slot
    | [], i => d.locals[i]!
    | slot :: _, 0 => slot
    | _ :: rest, i + 1 => search rest i

theorem slotAt_eq (d : Proc) (i : Nat) : slotAt d i = d.slots[i]! := by
  have search_eq (xs : List Slot) (j : Nat) :
      slotAt.search d xs j = (xs ++ d.locals)[j]! := by
    induction xs generalizing j with
    | nil => rfl
    | cons slot xs ih =>
      cases j with
      | zero => simp [slotAt.search]
      | succ j => simpa [slotAt.search] using ih j
  exact search_eq d.args i

theorem indexedSlot (d : Proc) (i : Nat) : d.slots.toArray[i]! = slotAt d i := by
  rw [slotAt_eq]
  simp [getElem!_def]

/-- All ordinal reads agree with the caller's declared slots. -/
abbrev Ordinals (d : Proc) := {get : Nat → Slot // get = slotAt d}

namespace Ordinals

abbrev direct (d : Proc) : Ordinals d := ⟨slotAt d,rfl⟩

def ofArray (d : Proc) (slots : Array Slot) (h : slots = d.slots.toArray) : Ordinals d :=
  ⟨fun i => slots[i]!, by subst slots; exact funext (indexedSlot d)⟩

theorem eq_direct (r : Ordinals d) : r = direct d := Subtype.ext r.property

end Ordinals

/-- Argument checking needs the caller's type parameters, lexical owner
    and indexed slots. It never needs to rebuild the procedure. -/
structure Caller where
  params : List String
  origin : String
  slot : Nat → Slot

def Caller.ofProc (d : Proc) : Caller := ⟨d.params,d.origin,slotAt d⟩

def Caller.indexed (d : Proc) (slots : Array Slot) : Caller :=
  ⟨d.params,d.origin,fun i => slots[i]!⟩

theorem Caller.indexed_eq (d : Proc) : indexed d d.slots.toArray = ofProc d := by
  simp only [indexed,ofProc,indexedSlot]

namespace SlotNames

abbrev Table := Std.HashMap String Nat

def add (xs : List (String × Nat)) (t : Table) :=
  xs.foldl (fun (t : Table) (x : String × Nat) => t.insertIfNew x.1 x.2) t

@[inline] private def insertName (s : Table × Nat) (slot : Slot) :=
  (s.1.insertIfNew slot.name s.2, s.2 + 1)

/-- Add slots in source order, keeping the first occurrence of each name. -/
private def addSlots (slots : Array Slot) (offset : Nat) (t : Table) :=
  (slots.foldl insertName (t,offset)).1

private theorem addSlots_eq (slots : Array Slot) (offset : Nat) (t : Table) :
    addSlots slots offset t = add ((slots.toList.map (·.name)).zipIdx offset) t := by
  have loop (xs : List Slot) (t : Table) (i : Nat) :
      (xs.foldl insertName (t,i)).1 = add ((xs.map (·.name)).zipIdx i) t := by
    induction xs generalizing t i with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,insertName,ih,List.map_cons,List.zipIdx_cons]
      rfl
  unfold addSlots
  rw [←Array.foldl_toList,loop]

def build (slots : Array Slot) : Table := addSlots slots 0 {}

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

private theorem lookup (xs : List String) (i : Nat) (w : String) :
    (xs.zipIdx i).lookup w = (xs.findIdx? (· == w)).map (i + ·) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.lookup,ih,List.findIdx?_cons]
    by_cases h : x = w
    · simp [h]
    · cases xs.findIdx? (· == w) <;> simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)] <;> omega

/-- The table selects the first matching slot, including in a growing frame. -/
theorem position (slots : Array Slot) (name : String) :
    (build slots)[name]? = slots.toList.findIdx? (·.name == name) := by
  rw [build,addSlots_eq,first,lookup,List.findIdx?_map]
  simp [Function.comp_def]

theorem index_eq (d : Proc) (name : String) :
    requireSlot name (build d.slots.toArray)[name]? = slotIndex d name := by
  rw [position,slotIndex_names,List.findIdx?_map]
  rfl

end SlotNames

abbrev SlotNames (slots : Array Slot) := {t : SlotNames.Table // t = SlotNames.build slots}

namespace SlotNames

def ofSlots (slots : Array Slot) : SlotNames slots := ⟨build slots, rfl⟩

@[inline] def push (t : SlotNames slots) (s : Slot) : SlotNames (slots.push s) :=
  ⟨t.val.insertIfNew s.name slots.size, by
    simp [t.property,build,addSlots_eq,add,List.zipIdx_append]⟩

@[inline] def append (t : SlotNames slots) (rest : Array Slot) : SlotNames (slots ++ rest) :=
  ⟨addSlots rest slots.size t.val, by
    simp [t.property,build,addSlots_eq,add,List.zipIdx_append]⟩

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
  ⟨t.val, by simp only [t.property,build,addSlots_eq,projected_modify slots i f (·.name) keep]⟩

/-- An evolving frame resolves the first slot with the requested name. -/
theorem position_eq (names : SlotNames slots) (name : String) :
    names.val[name]? = slots.toList.findIdx? (·.name == name) := by
  rw [names.property,position]

private theorem firstSlot (xs : List Slot) (p : Slot → Bool) :
    (xs.findIdx? p).map (xs[·]!) = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.findIdx?_cons,List.find?_cons]
    cases p x <;> simp [Option.map_map,Function.comp_def,←ih]

theorem found_eq (t : SlotNames slots) (name : String) :
    (t.val[name]?).map (slots[·]!) = slots.find? (·.name == name) := by
  rw [position_eq,←Array.find?_toList,←firstSlot]
  simp [getElem!_def]

end SlotNames
end Vive.Core.Check
