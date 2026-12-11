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

private def Slots.define (s : Slots reads yes no) (i : Nat) (input : Bool) (y n : Definition) :
    Slots (if input then reads.insert i else reads) ((i,y)::yes) ((i,n)::no) :=
  ⟨s.val.insert i ⟨input || (s.val.getD i {}).read, some y, some n⟩, by
    intro j
    simp only [Std.HashMap.getD_insert,s.property,effectsOf]
    by_cases h : i = j
    · subst j; cases input <;> simp [contains_insert]
    · have h' : (j == i) = false := by simp [Ne.symm h]
      cases input <;> simp [h,h',Ne.symm h,List.lookup_cons]⟩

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

private abbrev SiteEffects.readsWith (s : SiteEffects) (i : Nat) :=
  if s.withSlot i (·.read) then s.reads else i :: s.reads

def SiteEffects.read (s : SiteEffects) (i : Nat) :=
  {s with reads := s.readsWith i, slots := s.slots.map (Slots.read · i)}

/-- Record both exits of one actual in a single table update. A later
    occurrence can publish a definition without dropping an earlier read. -/
def SiteEffects.define (s : SiteEffects) (i : Nat) (input : Bool) (yes no : Definition) : SiteEffects :=
  let reads := if input then s.readsWith i else s.reads
  ⟨reads, (i,yes)::s.success, (i,no)::s.refusal, s.slots.map (Slots.define · i input yes no)⟩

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
