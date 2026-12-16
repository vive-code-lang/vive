-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Visibility.Cleanup
import Vive.Core.Reference.FrameOccupancy.Moving

/-! Track positions that can differ after an omitted write. A position
may later be reused for a different value. The two frames retain the
same releasable resources, including in positions outside the public
prefix, so unwinding any pair has the same effect. -/

namespace Vive.Compiler.Optimization
open Core Reference
abbrev Hidden := List Nat

namespace Hidden

def visible (m : Hidden) (i : Nat) := !m.contains i

def reveal (m : Hidden) (i : Nat) : Hidden := m.filter (· != i)

def covered (m n : Hidden) := m.all n.contains

theorem included (h : covered m n) (i : Nat) (hit : i ∈ m) : i ∈ n :=
  List.contains_iff_mem.mp (List.all_eq_true.mp h _ hit)

theorem itself (m : Hidden) : covered m m := by simp [covered]

/-- Hide a value only when it has no release effect. A slot with an
owner still contributes its exact value to the frame relation. -/
noncomputable def forget (v : Value) : Option Value := by
  classical
  exact if release v = id then none else some v

noncomputable def view (m : Hidden) := Visibility.project m.visible forget

private theorem repeated (v : Option Value) : (v.bind forget).bind forget = v.bind forget := by
  cases v <;> simp [forget] <;> split <;> simp_all [forget]

theorem widen (h : covered m n) : view n (view m s) = view n s := by
  apply Array.ext_getElem?
  intro i
  simp only [view,Visibility.project,Array.getElem?_mapIdx]
  cases slot : s[i]? with
  | none => rfl
  | some v =>
    by_cases hit : i ∈ m
    · simp [visible,hit,included h i hit,repeated]
    · simp [visible,hit]

theorem replace (m : Hidden) (i : Nat) (s : Slots) (v : Option Value) : (m.reveal i).view (s.set! i v) = (m.view s).set! i v := by
  apply Array.ext_getElem?
  intro j
  simp only [view,Visibility.project,Array.set!_eq_setIfInBounds,Array.getElem?_mapIdx,Array.getElem?_setIfInBounds,Array.size_mapIdx]
  by_cases hit : i = j
  · subst j
    have now : (m.reveal i).visible i := by simp [visible,reveal]
    by_cases room : i < s.size <;> simp [room,now]
  · have same : (reveal m i).visible j = m.visible j := by
      unfold visible reveal
      simp [List.contains_iff_mem,List.mem_filter,Ne.symm hit]
    simp [hit,same]

def Inert (slot : Option Value) := slot.bind forget = none

theorem overwrite (m : Hidden) (new : Inert x) (old : Inert s[i]!) (hit : i ∈ m) :
    m.view (s.set! i x) = m.view s := by
  have hidden : m.visible i = false := by simp [visible,hit]
  unfold Inert at new
  rw [CallInventory.value_eq_join] at old
  apply Array.ext_getElem?
  intro j
  by_cases same : i = j
  · subst j
    simp only [view,Visibility.project,Array.getElem?_mapIdx,hidden,Bool.false_eq_true,↓reduceIte]
    by_cases bound : i < s.size
    · rw [getElem?_pos s i bound] at old
      change s[i].bind forget = none at old
      simp [Array.set!_eq_setIfInBounds,bound,old,new]
    · simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,bound]
  · simp [view,Visibility.project,Array.set!_eq_setIfInBounds,same]

theorem write (m : Hidden) (new : release v = id) (old : Inert s[i]!) (hit : i ∈ m) :
    m.view (s.set! i (some v)) = m.view s :=
  m.overwrite (by simp [Inert,forget,new]) old hit

theorem unwind (m : Hidden) (s : Slots) (mem : Memory) (priority : List Nat := []) :
    releaseSlots (Cleanup.orderedSlots priority (m.view s)) mem = releaseSlots (Cleanup.orderedSlots priority s) mem := by
  apply Visibility.project_unwind
  intro i v _ _
  unfold forget
  split
  · rename_i pure_
    exact pure_.symm
  · rfl

end Hidden

def Agree (m : Hidden) (s t : Slots) := m.view s = m.view t

theorem Agree.size (eq : Agree m s t) : s.size = t.size := by
  simpa [Hidden.view,Visibility.project] using congrArg Array.size eq

theorem Agree.widen (eq : Agree m s t) (inc : m.covered n) : Agree n s t := by
  simpa only [Agree,Hidden.widen inc] using congrArg (Hidden.view n) eq

theorem Agree.set (eq : Agree m s t) (i : Nat) (v : Option Value) : Agree (m.reveal i) (s.set! i v) (t.set! i v) := by
  unfold Agree
  rw [Hidden.replace,Hidden.replace,eq]

theorem Agree.clear (eq : Agree m s t) (i : Nat) : Agree (m.reveal i) (s.set! i none) (t.set! i none) :=
  eq.set i none

theorem Agree.live (eq : Agree m s t) (ok : m.visible i) : liveAt s i = liveAt t i := by
  have at_ := congrArg (fun s => liveAt s i) eq
  simpa only [Hidden.view,Visibility.live ok] using at_

theorem Agree.inert {i : Nat} (eq : Agree m s t) (old : Hidden.Inert s[i]!) : Hidden.Inert t[i]! := by
  by_cases h : i < s.size
  · have g : i < t.size := eq.size ▸ h
    have both := congrArg (fun xs : Slots => xs[i]?) eq
    simp only [Hidden.view,Visibility.project,Array.getElem?_mapIdx,getElem?_pos s i h,getElem?_pos t i g,
      Option.map,Option.some.injEq] at both
    simp only [Hidden.Inert,getElem!_pos s i h,getElem!_pos t i g] at old ⊢
    cases vis : m.visible i <;> simp only [vis,Bool.false_eq_true,↓reduceIte] at both
    · exact both.symm.trans old
    · rwa [←both]
  · rw [getElem!_neg t i (eq.size ▸ h)]
    rfl

theorem Agree.word (eq : Agree m s t) (ok : Visibility.argument m.visible a) : readArg s a = readArg t a := by
  have at_ := congrArg (fun s => readArg s a) eq
  simpa only [Hidden.view,Visibility.word ok] using at_

theorem Agree.omit (eq : Agree m s t) (inc : m.covered n) (included : d ∈ n)
    (new : release v = id) (old : Hidden.Inert s[d]!) : Agree n (s.set! d (some v)) t := by
  unfold Agree
  rw [Hidden.write _ new old included]
  exact eq.widen inc

theorem Agree.public_ (eq : Agree m s t) (ok : ∀ i ∈ m, count ≤ i) : Visibility.PrefixEqual count s t := by
  intro i hi
  have outside : i ∉ m := fun hit => by have := ok _ hit; omega
  have yes : m.visible i := by simp [Hidden.visible,outside]
  have both := congrArg (fun s : Slots => s[i]?) eq
  simp only [Hidden.view,Visibility.get yes] at both
  rw [CallInventory.value_eq_join,CallInventory.value_eq_join,both]

theorem Agree.unwind (eq : Agree m s t) (priority : List Nat := []) :
    releaseSlots (Cleanup.orderedSlots priority s) mem = releaseSlots (Cleanup.orderedSlots priority t) mem := by
  rw [←m.unwind s mem priority,eq,m.unwind t mem priority]

theorem Agree.move (eq : Agree m s t) (args : List Nat) : Agree m (moveArgs s args) (moveArgs t args) := by
  simpa only [Agree,Hidden.view,Visibility.move] using congrArg (fun slots => moveArgs slots args) eq

theorem Agree.restore (eq : Agree m s t) (visible : ∀ i ∈ args, m.visible i = true)
    (inputs : Visibility.PrefixEqual args.length x y) : Agree m (restoreArgs s args x) (restoreArgs t args y) := by
  unfold Agree Hidden.view
  rw [Visibility.restore visible inputs,Visibility.restore visible (s := y) (t := y) (fun _ _ => rfl)]
  exact congrArg (fun slots => restoreArgs slots args y) eq

end Vive.Compiler.Optimization
