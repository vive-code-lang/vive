-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Names
import Vive.Core.SSA.Search
import Std.Data.HashMap.Lemmas

/-! Reads, writes on each exit and incoming edges let the name reader
    work independently of the Core instruction set. -/
namespace Vive.Core.SSA.Builder

inductive Definition where
  | value (v : Value)
  | copy (source : Nat)
  deriving Inhabited

structure SlotEffect where
  read : Bool := false
  yes : Option Definition := none
  no : Option Definition := none

private abbrev Changes := List (Nat × Definition)

private abbrev effectsOf (reads : List Nat) (yes no : Changes) (i : Nat) : SlotEffect :=
  ⟨reads.contains i, yes.lookup i, no.lookup i⟩

private abbrev Slots (reads : List Nat) (yes no : Changes) :=
  {table : Std.HashMap Nat SlotEffect // ∀ i, table.getD i {} = effectsOf reads yes no i}

private theorem contains_insert (reads : List Nat) (i j : Nat) :
    (reads.insert i).contains j = (i == j || reads.contains j) := by
  exact Bool.eq_iff_iff.mpr (by simp [List.mem_insert_iff,eq_comm (a:=j) (b:=i)])

private def Slots.read (s : Slots reads yes no) (i : Nat) : Slots (reads.insert i) yes no :=
  ⟨s.val.insert i {s.val.getD i {} with read := true}, by
    intro j
    simp only [Std.HashMap.getD_insert,s.property,effectsOf,contains_insert]
    by_cases h : i = j
    · subst j; simp
    · simp [h]⟩

private def Slots.write (s : Slots reads yes no) (ok : Bool) (i : Nat) (v : Definition) :
    Slots reads (if ok then (i,v)::yes else yes) (if ok then no else (i,v)::no) :=
  let entry := s.val.getD i {}
  ⟨s.val.insert i (if ok then {entry with yes := some v} else {entry with no := some v}), by
    intro j
    simp only [Std.HashMap.getD_insert,entry,s.property,effectsOf]
    by_cases h : i = j
    · subst j; cases ok <;> simp
    · have h' : (j == i) = false := by simp [Ne.symm h]
      cases ok <;> simp [h,h',List.lookup_cons]⟩

structure SiteEffects where
  reads : List Nat := []
  success : List (Nat × Definition) := []
  refusal : List (Nat × Definition) := []
  private slots : Option (Slots reads success refusal) := none
  deriving Inhabited

def SiteEffects.wide (arity : Nat) : Bool := arity ≥ 64

/-- Wide calls query the same slots for read insertion, reaching definitions
    and operand binding. Short instructions keep their ordered lists alone. -/
def SiteEffects.start (width : Nat) : SiteEffects :=
  { slots := if wide width then some ⟨.emptyWithCapacity width, by simp [effectsOf]⟩ else none }

abbrev SiteEffects.withSlot (s : SiteEffects) (i : Nat) (f : SlotEffect → α) := f (effectsOf s.reads s.success s.refusal i)

@[inline] private def indexedSlot (s : SiteEffects) (i : Nat) (f : SlotEffect → α) :=
  match s.slots with
  | none => s.withSlot i f
  | some t => f (t.val.getD i {})

@[csimp] private theorem slot_eq : @SiteEffects.withSlot = @indexedSlot := by
  funext α s i f
  unfold indexedSlot
  cases s.slots with
  | none => rfl
  | some t => exact congrArg f (t.property i).symm

def SiteEffects.read (s : SiteEffects) (i : Nat) :=
  {s with reads := if s.withSlot i (·.read) then s.reads else i :: s.reads, slots := s.slots.map (Slots.read · i)}

def SiteEffects.write (s : SiteEffects) (ok : Bool) (i : Nat) (v : Definition) :=
  if ok then {s with success := (i,v) :: s.success, slots := s.slots.map (Slots.write · true i v)}
  else {s with refusal := (i,v) :: s.refusal, slots := s.slots.map (Slots.write · false i v)}

def SiteEffects.definition (s : SiteEffects) (exit : Exit) (i : Nat) :=
  match exit with
  | .success => s.withSlot i (·.yes)
  | .refusal => s.withSlot i (·.no)
  | .preflight => none

structure CFG where
  entry : Array Bool
  fixedInputs : Array Bool
  effects : Array SiteEffects
  predecessors : Array (List Edge)
  sharedIncoming : Array Edge
  heads : Array Nat
  writes : Array (Array (Nat × Definition))

/-- Find the last write before a use, within its own basic block. -/
def CFG.localWrite? (cfg : CFG) (head pc slot : Nat) : Option (Nat × Definition) :=
  latest? cfg.writes[slot]! head pc

@[inline] def CFG.previous (cfg : CFG) (pc slot : Nat) : Option (Nat × Definition) :=
  let head := cfg.heads[pc]!
  if head != pc then cfg.localWrite? head pc slot else none

end Vive.Core.SSA.Builder
