-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Analysis.Membership
import Vive.Core.IR.Declarations

/-! Bank cleanup protects retained value inputs. Other words and
    direct array owners are cleared in frame order. -/
namespace Vive.Core.ValueInputs

/-- The caller's retained word sits outside the body-visible copies. -/
def retained (d : Proc) (i : Nat) := d.args[i]?.any fun s =>
  (s.binding matches some (.value _)) || d.valueInputs.contains s.name

abbrev bankType (ty : Ty) := ty == .word || ty == .owner

abbrev clears (held : Bool) (ty : Ty) := !held && bankType ty

/-- The scheduler and frame comparisons observe only these slot properties. -/
structure BankSlot where
  index : Nat
  ty : Ty
  held : Bool
  deriving DecidableEq

def bankSlot (d : Proc) (entry : Slot × Nat) : BankSlot :=
  ⟨entry.2, entry.1.ty, retained d entry.2⟩

abbrev BankSlot.clear? (s : BankSlot) : Option Nat :=
  if clears s.held s.ty then some s.index else none

def clearing (d : Proc) (entry : Slot × Nat) := (bankSlot d entry).clear?

def cleanup (d : Proc) := d.slots.zipIdx.filterMap (clearing d)

def bankLayout (d : Proc) := d.slots.zipIdx.map (bankSlot d)

/-- Traverse the physical bank layout in declaration order. -/
def foldBanks (d : Proc) (init : α) (step : α → BankSlot → α) :=
  (bankLayout d).foldl step init

@[inline] private def atSlot (arity : Nat) (named : String → Bool) (i : Nat) (slot : Slot) : BankSlot :=
  ⟨i, slot.ty, i < arity && ((slot.binding matches some (.value _)) || named slot.name)⟩

@[inline] private def indexedBanks (d : Proc) (init : α) (step : α → BankSlot → α) :=
  let arity := d.args.length
  Analysis.withMembers d.valueInputs.length d.valueInputs fun named =>
    Analysis.Indexed.foldl d.slots init fun acc i slot =>
      step acc (atSlot arity named i slot)

@[csimp] private theorem foldBanks_eq : @foldBanks = @indexedBanks := by
  funext α d init step
  let fast (e : Slot × Nat) := atSlot d.args.length d.valueInputs.contains e.2 e.1
  change (d.slots.zipIdx.map (bankSlot d)).foldl step init = d.slots.zipIdx.foldl (fun acc e => step acc (fast e)) init
  rw [← List.foldl_map (f := fast)]
  congr 1
  apply List.map_congr_left
  rintro ⟨slot, i⟩ mem
  have at_ := List.mk_mem_zipIdx_iff_getElem?.mp mem
  by_cases arg : i < d.args.length
  · rw [Proc.slots, List.getElem?_append_left arg] at at_
    simp [bankSlot, fast, atSlot, retained, arg, at_]
  · simp [bankSlot, fast, atSlot, retained, arg, getElem?_neg d.args i arg]

private def indexedLayout (d : Proc) := (foldBanks d [] fun out s => s :: out).reverse

@[csimp] private theorem bankLayout_eq : bankLayout = indexedLayout := by
  funext d
  simp [indexedLayout, foldBanks]

private def indexedCleanup (d : Proc) :=
  (foldBanks d [] fun out slot =>
    match slot.clear? with
    | some i => i :: out
    | none => out).reverse

@[csimp] private theorem cleanup_eq : cleanup = indexedCleanup := by
  funext d
  apply Eq.trans (b := ((cleanup d).foldl (fun out i => i :: out) []).reverse)
  · simp
  simp only [cleanup, indexedCleanup, foldBanks, bankLayout, List.foldl_filterMap, List.foldl_map]
  congr 2
  funext out entry
  unfold clearing
  cases (bankSlot d entry).clear? <;> rfl

/-- Relate the ordered release list to a single declared slot. -/
theorem mem_cleanup (d : Proc) (i : Nat) :
    i ∈ cleanup d ↔ d.slots[i]?.any (fun slot => clears (retained d i) slot.ty) := by
  simp only [cleanup, List.mem_filterMap, List.mem_zipIdx_iff_getElem?, clearing, BankSlot.clear?, bankSlot]
  constructor
  · rintro ⟨⟨slot, j⟩, found, hit⟩
    split at hit <;> try contradiction
    cases Option.some.inj hit
    simp [found, *]
  · cases found : d.slots[i]? with
    | none => simp
    | some slot =>
      intro yes
      exact ⟨(slot, i), found, if_pos yes⟩

end Vive.Core.ValueInputs
