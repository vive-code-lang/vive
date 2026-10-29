import Vive.Values.Reference.CallCustody
import Vive.Values.Reference.ReleaseProof

/-! Where the owning inventory of each caller slot goes when a procedure is entered. -/
namespace Vive.Values.Reference.CallInventory
open Destruction

/-- Select any property of a whole owning inventory, such as containing a
    particular storage ID or an opaque family and token. -/
def Carries (select : Inventory → Prop) (slots : Slots) (i : Nat) : Prop :=
  ∃ v t, slots[i]?.join = some v ∧ Holds v t ∧ select t

/-- Every selected entry in the callee comes from the indicated caller slot.
    The suspended caller keeps exactly the unpassed entries. -/
structure Partition (select : Inventory → Prop) (before entered saved : Slots) (args : List Nat) : Prop where
  callee : ∀ j, Carries select entered j ↔ ∃ i, args[j]? = some i ∧ Carries select before i
  caller : ∀ k, Carries select saved k ↔ k ∉ args ∧ Carries select before k

private theorem joined {x : Option (Option Value)} : x.join = some v ↔ x = some (some v) := by
  cases x <;> simp

theorem value_eq_join (s : Slots) (i : Nat) : s[i]! = s[i]?.join := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  cases s[i]? <;> rfl

private theorem whole_of_selected {select : Inventory → Prop} (account : Holds v t)
    (selected : select t) (empty : ¬select {}) :
    ∀ view, v ≠ .byteView view := by
  intro view same
  subst v
  exact empty (byte_view_empty account ▸ selected)

private theorem entered_iff {v : Value} {j : Nat} (prepared : prepareCall s args windows = .ok (some (actual, parents)))
    (whole : ∀ (view : ByteView), v ≠ .byteView view) :
    (entrySlots callee actual)[j]? = some (some v) ↔ ∃ i, args[j]? = some i ∧ s[i]! = some v := by
  constructor
  · intro live
    by_cases formal : j < actual.size
    · rw [entrySlots, Array.getElem?_append_left formal] at live
      exact prepare_whole_source prepared whole live
    · obtain ⟨view, same⟩ := entry_local_byte callee actual j (Nat.le_of_not_gt formal) live
      exact False.elim (whole view same)
  · rintro ⟨i, index, source⟩
    exact (CallCustody.entered_slot prepared (List.mem_zipIdx_iff_getElem?.mpr index) source whole).1

/-- A real successful call partitions the complete current frame, leaves older
    callers in place, and changes no memory. Initial byte literals and projected
    windows have empty inventories. -/
theorem step (program : Checked) (policy : RunPolicy) (f : Machine.Frame)
    (stack : List Machine.Continuation) (mem : Memory) (select : Inventory → Prop) (empty : ¬select {})
    (site : f.proc.code[f.pc]? = some (.step (.call name types args windows) yes no))
    (prepared : prepareCall f.slots args windows = .ok (some (actual, parents)))
    (resolved : Machine.findProc program name = .ok callee) (ordinary : callee.decl.foreignSymbol.isSome = false) :
    ∃ next saved, Machine.advance program policy f stack mem = .ok (.next next (saved :: stack) mem) ∧
      Partition select f.slots next.slots saved.caller.slots args := by
  refine ⟨Machine.frame callee actual, ⟨{ f with slots := moveArgs f.slots args }, args, parents, yes, no⟩, ?_, ?_⟩
  · simp [Machine.advance, site, prepared, resolved, ordinary, bind, Except.bind, pure, Except.pure]
  · constructor
    · intro j
      change Carries select (entrySlots callee actual) j ↔ _
      constructor
      · rintro ⟨v, t, live, account, selected⟩
        obtain ⟨i, index, source⟩ := (entered_iff prepared (whole_of_selected account selected empty)).mp
          (joined.mp live)
        exact ⟨i, index, v, t, (value_eq_join _ _).symm.trans source, account, selected⟩
      · rintro ⟨i, index, v, t, source, account, selected⟩
        refine ⟨v, t, joined.mpr ?_, account, selected⟩
        exact (entered_iff prepared (whole_of_selected account selected empty)).mpr
          ⟨i, index, (value_eq_join _ _).trans source⟩
    · intro k
      change Carries select (moveArgs f.slots args) k ↔ _
      unfold Carries
      rw [CallCustody.saved_slot]
      by_cases passed : k ∈ args <;> simp [passed]

/-- An inventory selected in exactly one caller slot has exactly one callee
    position after transfer through an admitted unique argument. -/
theorem Partition.moved (parts : Partition select before entered saved args)
    (single : ∀ k, Carries select before k ↔ k = i) (position : args[j]? = some i) (once : args.count i = 1) :
    (∀ k, Carries select entered k ↔ k = j) ∧ ∀ k, ¬Carries select saved k := by
  constructor
  · intro k
    rw [parts.callee]
    constructor
    · rintro ⟨n, arg, carrying⟩
      exact CallCustody.unique_position once ((single n).mp carrying ▸ arg) position
    · rintro rfl
      exact ⟨i, position, (single i).mpr rfl⟩
  · intro k carrying
    obtain ⟨outside, old⟩ := (parts.caller k).mp carrying
    exact outside ((single k).mp old ▸ List.mem_of_getElem? position)

/-- A selected inventory in an unpassed slot remains only in the saved caller. -/
theorem Partition.retained (parts : Partition select before entered saved args)
    (single : ∀ k, Carries select before k ↔ k = i) (unpassed : i ∉ args) :
    (∀ k, ¬Carries select entered k) ∧ ∀ k, Carries select saved k ↔ k = i := by
  constructor
  · intro k carrying
    obtain ⟨n, arg, old⟩ := (parts.callee k).mp carrying
    exact unpassed ((single n).mp old ▸ List.mem_of_getElem? arg)
  · intro k
    rw [parts.caller, single]
    constructor
    · exact And.right
    · rintro rfl
      exact ⟨unpassed, rfl⟩

end Vive.Values.Reference.CallInventory
