-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Safety
import Vive.Core.Reference.Visibility.Cleanup

/-! Two copies of one allocation have the same length and may differ
    at any set of offsets. Each difference carries its own proof that the
    offset can stay unread until it is overwritten. -/
namespace Vive.Compiler.Optimization.OwnerDefaults
open Core Reference

structure Patch where
  before : Array UInt64
  after : Array UInt64
  size : after.size = before.size

namespace Patch

def SafeAt (d : Patch) (g : Checked) (p : Site) :=
  ∀ i, d.before[i]? ≠ d.after[i]? → Safe g d.before.size i p

def Permitted (d : Patch) (g : Checked) (a : Action) :=
  ∀ i, d.before[i]? ≠ d.after[i]? → a.Permits i (Safe g d.before.size i)

variable {d : Patch}

theorem SafeAt.step (h : d.SafeAt g p) (changed : d.before ≠ d.after) :
    ∃ a, action g d.before.size p = some a ∧ d.Permitted g a := by
  classical
  have diff : ∃ i : Nat, d.before[i]? ≠ d.after[i]? := by
    apply Classical.byContradiction
    intro no
    exact changed (Array.ext_getElem? (by simpa using no))
  obtain ⟨i,hi⟩ := diff
  obtain ⟨a,found,_⟩ := (h i hi).unfold
  refine ⟨a,found,?_⟩
  intro j hj
  obtain ⟨b,other,ok⟩ := (h j hj).unfold
  cases Option.some.inj (other.symm.trans found)
  exact ok

theorem Permitted.pass (hit : d.Permitted g (.pass xs)) (mem : q ∈ xs) :
    d.SafeAt g q := fun _ h => hit _ h _ mem

theorem Permitted.read (hit : d.Permitted g (.read i q)) :
    d.before[i]? = d.after[i]? ∧ d.SafeAt g q :=
  ⟨Classical.byContradiction fun h => (hit _ h).1 rfl, fun _ h => (hit _ h).2⟩

def write (d : Patch) (i : Nat) (v : UInt64) : Patch :=
  ⟨d.before.set! i v,d.after.set! i v,by simp [d.size]⟩

theorem Permitted.write (hit : d.Permitted g (.write i q)) : (d.write i v).SafeAt g q := by
  intro j hj
  simp only [Patch.write,Array.set!_eq_setIfInBounds] at hj
  by_cases same : j = i
  · subst j
    by_cases bound : i < d.before.size
    · simp [Array.setIfInBounds,d.size,bound] at hj
    · have outside : ¬i < d.after.size := by simpa [d.size] using bound
      simp [Array.setIfInBounds,bound,outside,getElem?_neg d.before i bound,getElem?_neg d.after i outside] at hj
  · rw [Array.getElem?_setIfInBounds_ne (Ne.symm same),Array.getElem?_setIfInBounds_ne (Ne.symm same)] at hj
    simpa [Patch.write] using hit j hj same

theorem SafeAt.write (safe : d.SafeAt g q) : (d.write i v).SafeAt g q :=
  Permitted.write (fun j hj _ => safe j hj)

def value (d : Patch) : Value → Value
  | .owner id cells => .owner id (if cells = d.before then d.after else cells)
  | x => x

def edit (d : Patch) (x : Value) := some (d.value x)

def slots (d : Patch) (at_ : Nat) := Visibility.project (· != at_) d.edit

theorem live {s : Slots} {id : Nat} (h : s[i]? = some (some (.owner id d.before))) :
    liveAt s i = .ok (.owner id d.before) ∧ liveAt (d.slots i s) i = .ok (.owner id d.after) := by
  simp [liveAt,slots,Visibility.project,h,edit,value]

theorem slot (d : Patch) (at_ : Nat) (s : Slots) (i : Nat) :
    (d.slots at_ s)[i]! = if i = at_ then s[i]!.bind d.edit else s[i]! := by
  by_cases hit : i = at_
  · subst i
    simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,slots,Visibility.project,Array.getElem?_mapIdx]
    cases h : s[at_]? <;> simp <;> rfl
  · rw [if_neg hit]
    exact Visibility.slot (by simp [hit])

theorem same (eq : d.before = d.after) : d.slots i s = s := by
  have id_ : ∀ v, d.value v = v := by
    intro v
    unfold value
    split
    · split <;> simp_all
    · rfl
  apply Array.ext_getElem?
  intro k
  simp only [slots,Visibility.project,Array.getElem?_mapIdx]
  cases s[k]? with
  | none => rfl
  | some v => cases v <;> simp [edit,id_]

theorem held (changed : d.slots i s ≠ s) : ∃ id, s[i]? = some (some (.owner id d.before)) := by
  classical
  apply Classical.byContradiction
  intro no
  have id_ (v) (h : s[i]? = some (some v)) : d.edit v = some v := by
    unfold edit value
    split
    · split
      · rename_i id cells eq
        exact (no ⟨id,eq ▸ h⟩).elim
      · rfl
    · rfl
  apply changed
  apply Array.ext_getElem?
  intro k
  by_cases hit : k = i
  · subst k
    simp only [slots,Visibility.project,Array.getElem?_mapIdx]
    cases h : s[i]? with
    | none => rfl
    | some v => cases v <;> simp [id_,h]
  · exact Visibility.get (by simp [hit])

theorem replace (d : Patch) (s : Slots) (i : Nat) (v : Option Value) :
    (d.slots i s).set! i v = s.set! i v := by
  apply Array.ext_getElem?
  intro k
  simp only [Array.set!_eq_setIfInBounds]
  by_cases eq : i = k
  · subst k
    by_cases hit : i < s.size
    · simp [Array.setIfInBounds,slots,hit]
    · simp [Array.setIfInBounds,slots,Visibility.project,hit,getElem?_neg s i hit]
  · simp only [Array.getElem?_setIfInBounds_ne eq]
    exact Visibility.get (by simp [Ne.symm eq])

theorem install (d : Patch) (s : Slots) (i id : Nat) :
    d.slots i (s.set! i (some (.owner id d.before))) = s.set! i (some (.owner id d.after)) := by
  rw [slots,Visibility.hidden_write (by simp)]
  change (d.slots i s).set! i _ = _
  rw [replace]
  simp [edit,value]

theorem word (d : Patch) (s : Slots) (i j : Nat) (w : UInt64) :
    d.slots i (s.set! j (some (.word w))) = (d.slots i s).set! j (some (.word w)) := by
  by_cases h : j = i
  · exact Visibility.hidden_write (by simp [h])
  · exact Visibility.write (by simp [h])

theorem readArg (d : Patch) (s : Slots) (i : Nat) (a : Arg) :
    Reference.readArg (d.slots i s) a = Reference.readArg s a := by
  by_cases changed : d.slots i s = s
  · rw [changed]
  obtain ⟨id,h⟩ := held changed
  cases a with
  | lit _ => rfl
  | reg j =>
    by_cases eq : j = i
    · subst j
      obtain ⟨before,after⟩ := live h
      simp only [Reference.readArg,before,after]; rfl
    · exact Visibility.reg (by simp [eq])

theorem unwind (d : Patch) (s : Slots) (i : Nat) (m : Memory) (priority : List Nat := []) :
    releaseSlots (Cleanup.orderedSlots priority (d.slots i s)) m = releaseSlots (Cleanup.orderedSlots priority s) m := by
  apply Visibility.project_unwind
  intro j v _ _
  funext mem
  change release (d.value v) mem = release v mem
  unfold value
  split
  · split <;> simp_all [release,d.size]
  · rfl

end Patch

end Vive.Compiler.Optimization.OwnerDefaults
