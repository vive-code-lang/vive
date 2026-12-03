import Vive.Core.Requirements.Structural
import Vive.Core.Reference.CallInventory
import Vive.Core.Check.ReturnAdmission

/-! Inventory of the caller immediately after either ordinary return. -/
namespace Vive.Core.Reference.ReturnInventory
open CallInventory Destruction

private theorem agrees {s t : Slots} {i j : Nat} {select : Inventory → Prop}
    (same : s[i]?.join = t[j]?.join) :
    Carries select s i ↔ Carries select t j := by
  unfold Carries
  rw [same]

private theorem overwritten_empty {select : Inventory → Prop} (empty : ¬select {})
    (s : Slots) (j : Nat) (view : ByteView) : ¬Carries select (s.set! j (some (.byteView view))) j := by
  rintro ⟨v, account, live, held, chosen⟩
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self] at live
  split at live
  · have same : Value.byteView view = v := Option.some.inj live
    subst v
    exact empty (byte_view_empty held ▸ chosen)
  · contradiction

private theorem parents_carry {select : Inventory → Prop} (empty : ¬select {}) (parents : List (Nat × ByteView))
    (s : Slots) (j : Nat) : Carries select (restoreParents parents s) j ↔
      (∀ view, (j,view) ∉ parents) ∧ Carries select s j := by
  induction parents generalizing s with
  | nil => simp [restoreParents]
  | cons head rest ih =>
    obtain ⟨k, parent⟩ := head
    change Carries select (restoreParents rest (s.set! k (some (.byteView parent)))) j ↔ _
    rw [ih]
    by_cases same : k = j
    · subst k
      constructor
      · rintro ⟨_, live⟩
        exact (overwritten_empty empty s j parent live).elim
      · rintro ⟨absent, _⟩
        exact (absent parent (by simp)).elim
    · have unchanged : (s.set! k (some (.byteView parent)))[j]? = s[j]? := by
        simp [Array.set!_eq_setIfInBounds, same]
      rw [agrees (congrArg Option.join unchanged)]
      constructor
      · rintro ⟨absent, live⟩
        refine ⟨?_, live⟩
        intro view member
        rcases List.mem_cons.mp member with first | later
        · exact same (congrArg Prod.fst first).symm
        · exact absent view later
      · rintro ⟨absent, live⟩
        exact ⟨fun view member => absent view (List.mem_cons_of_mem _ member), live⟩

private theorem last_split {args : List Nat} {i : Nat} (member : i ∈ args) :
    ∃ front later, args = front ++ i :: later ∧ i ∉ later := by
  induction args with
  | nil => cases member
  | cons a rest ih =>
    by_cases again : i ∈ rest
    · obtain ⟨front, later, split, absent⟩ := ih again
      exact ⟨a :: front, later, by simp [split], absent⟩
    · have first := (List.mem_cons.mp member).resolve_right again
      exact ⟨[], rest, by simp [first], again⟩

/-- Every moved actual receives a write on return. Repeated actuals
    select the last formal, and an unpassed slot keeps its original value. -/
theorem restore_moved (s values : Slots) (xs : List Nat) :
    restoreArgs (moveArgs s xs) xs values = restoreArgs s xs values := by
  apply Array.ext (by simp [restoreArgs_size, moveArgs_size])
  intro i moved kept
  have inside : i < s.size := by simpa only [restoreArgs_size] using kept
  have equal : (restoreArgs (moveArgs s xs) xs values)[i]? = (restoreArgs s xs values)[i]? := by
    by_cases used : i ∈ xs
    · obtain ⟨front, later, rfl, last⟩ := last_split used
      rw [Range.restore_last_actual _ _ _ _ _ (by simpa only [moveArgs_size] using inside) last,
        Range.restore_last_actual _ _ _ _ _ inside last]
    · rw [Range.call_other _ _ _ _ used, Range.restore_unpassed _ _ _ _ used]
  simpa [moved, kept] using equal

private theorem last_carry {select : Inventory → Prop} (empty : ¬select {}) (s vals : Slots)
    (parents : List (Nat × ByteView)) (front later : List Nat) (i : Nat)
    (inside : i < s.size) (last : i ∉ later) :
    Carries select (restoreArgs s (front ++ i :: later) (restoreParents parents vals)) i ↔
      (∀ view, (front.length,view) ∉ parents) ∧ Carries select vals front.length := by
  have moved := Range.restore_last_actual s (restoreParents parents vals) front later i inside last
  have equal := (congrArg Option.join moved).trans (value_eq_join (restoreParents parents vals) front.length)
  rw [agrees equal, parents_carry empty]

/-- A caller slot left unpassed keeps its own inventory. A passed slot takes
    the current inventory of the last corresponding formal unless restoring
    a captured byte parent replaces that formal. This covers both return
    edges even when read-only arguments repeat. -/
theorem step (program : Checked) (policy : RunPolicy) (f : Machine.Frame) (saved : Machine.Continuation)
    (rest : List Machine.Continuation) (mem : Memory) (select : Inventory → Prop) (empty : ¬select {})
    (site : f.proc.code[f.pc]? = some (.ret ok)) :
    ∃ resumed, Machine.advance program policy f (saved :: rest) mem = .ok (.next resumed rest mem) ∧
      resumed.pc = (if ok then saved.yes else saved.no) ∧ ∀ i, i < saved.caller.slots.size →
        (Carries select resumed.slots i ↔
          (i ∉ saved.args ∧ Carries select saved.caller.slots i) ∨
          ∃ front later, saved.args = front ++ i :: later ∧ i ∉ later ∧
            (∀ view, (front.length,view) ∉ saved.parents) ∧ Carries select f.slots front.length) := by
  let vals := restoreParents saved.parents f.slots
  let slots := restoreArgs saved.caller.slots saved.args vals
  refine ⟨{ saved.caller with pc := if ok then saved.yes else saved.no, slots }, ?_, rfl, ?_⟩
  · simp [Machine.advance, site, slots, vals, pure, Except.pure]
  · intro i inside
    change Carries select slots i ↔ _
    have keep (outside : i ∉ saved.args) : Carries select slots i ↔ Carries select saved.caller.slots i :=
      agrees (congrArg Option.join (Range.restore_unpassed _ _ _ _ outside))
    have last (front later : List Nat) (layout : saved.args = front ++ i :: later) (absent : i ∉ later) :
        Carries select slots i ↔ (∀ view, (front.length,view) ∉ saved.parents) ∧ Carries select f.slots front.length := by
      change Carries select (restoreArgs _ saved.args _) i ↔ _
      rw [layout]
      exact last_carry empty _ _ _ front later i inside absent
    constructor
    · intro live
      by_cases member : i ∈ saved.args
      · obtain ⟨front, later, layout, absent⟩ := last_split member
        exact Or.inr ⟨front, later, layout, absent, (last front later layout absent).mp live⟩
      · exact Or.inl ⟨member, (keep member).mp live⟩
    · rintro (⟨outside, live⟩ | ⟨front, later, layout, absent, live⟩)
      · exact (keep outside).mpr live
      · exact (last front later layout absent).mpr live

/-- If the frame realizes the checker's vacant slots, an admitted ordinary
    return cannot discard an owning local that was left live. -/
theorem local_not_carried {slot : Slot} {j : Nat} (d : Proc) (live : Check.Live) (vals : Slots) (select : Inventory → Prop)
    (accepted : Check.checkReturn d live ok = .ok ()) (declared : d.locals[j]? = some slot)
    (ordinary : slot.canForget = false) (literal : slot.byteSource.isSome = false)
    (vacancies : ∀ (i : Nat), live[i]! = SlotState.vacant → vals[i]?.join = none) :
    ¬Carries select vals (d.args.length + j) := by
  have vacant := Check.ReturnAdmission.local_vacant d live ok accepted declared ordinary literal
  rintro ⟨_, _, value, _, _⟩
  rw [vacancies _ vacant] at value
  contradiction

end Vive.Core.Reference.ReturnInventory
