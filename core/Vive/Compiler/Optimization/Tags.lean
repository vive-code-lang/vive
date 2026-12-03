-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.StorageFlow
import Vive.Core.Reference.FrameOccupancy.Composition

/-! Track word values and vacancies using only successful writes and
slots retained across operations. A word that might be vacant is inert
during fault unwind. A definite word can additionally be read. -/
namespace Vive.Compiler.Optimization.Tags
open Core Reference FrameOccupancy.Composition
abbrev Tag := Nat × Bool
abbrev Table := List Tag

def known (present : Bool) (v : Option Value) := (∃ word, v = some (.word word)) ∨ (present = false ∧ v = none)
def means (tag : Tag) (s : Slots) := known tag.2 s[tag.1]?.join
abbrev Held := Flow.Holds means

def join (old incoming : Table) :=
  let other := Std.HashSet.ofList incoming
  old.filterMap fun (i,must) =>
    if other.contains (i,true) then some (i,must)
    else if other.contains (i,false) then some (i,false)
    else none

theorem joined (eq : join old out == old) (held : Held out s) : Held old s := by
  rw [←beq_iff_eq.mp eq]
  intro tag h
  obtain ⟨⟨i,b⟩,_,hit⟩ := List.mem_filterMap.mp h
  dsimp only at hit
  split at hit
  · rename_i present
    cases hit
    have got := held (i,true) (by simpa [Std.HashSet.contains_ofList] using present)
    left; exact got.resolve_right (by simp)
  · split at hit <;> try contradiction
    rename_i optional
    cases hit
    exact held _ (by simpa [Std.HashSet.contains_ofList] using optional)

private def written : Op → Option Nat
  | .set i _ | .bin _ i .. | .countZeros _ i _ | .select _ i .. => some i
  | _ => none

private theorem writes (found : written op = some i) (ran : runOp policy slots m op = .ok out) :
    ∃ v, out.slots = slots.set! i (some (.word v)) := by
  cases op <;> cases found
  all_goals
    simp only [runOp] at ran
    repeat' obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    cases ran
    exact ⟨_,rfl⟩

private def capture (size : Nat) (op : Op) : Option Tag := do
  let i ← written op
  if i < size then some (i,true) else none

def tracker : Flow.Tracker Tag where
  meaning := means
  keep := fun f v => f v.1
  same := by
    intro f x s t use match_ known
    unfold means at *
    rw [match_ _ use]
    exact known
  capture := fun size _ op _ => (capture size op).toList
  captured := by
    intro _ _ _ _ _ _ _ ran _ hit
    obtain ⟨i,found,smaller⟩ := Option.bind_eq_some.mp (Option.mem_toList.mp hit)
    split at smaller <;> try contradiction
    rename_i inside
    cases smaller
    obtain ⟨v,stored⟩ := writes found ran
    left
    exact ⟨v,by simp [stored,Array.set!_eq_setIfInBounds,inside]⟩
  passive := by
    intro _ _ op _ h
    cases op <;> first | rfl | contradiction

private def install (fs : Facts) (x : Tag) :=
  fs.set! x.1 (if x.2 then .data .word else .possible .word)

def shape (ts : Table) (width : Nat) : Facts := ts.foldl install (Array.replicate width .unknown)

private theorem describes (h : known must value) :
    (if must then Fact.data .word else Fact.possible .word).Holds rs args value := by
  rcases h with ⟨word,rfl⟩|⟨rfl,rfl⟩
  · cases must
    · intro v hit; cases hit; constructor
    · exact ⟨_,rfl,by constructor⟩
  · intro v hit; cases hit

theorem matched (facts : Held ts s) (size : s.size = width) : Matches rs args (shape ts width) s := by
  unfold shape
  refine ts.foldlRecOn (motive := fun fs => Matches rs args fs s) install ?_ ?_
  · refine ⟨by simp [size],?_⟩
    intro i
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_replicate]
    split <;> trivial
  intro fs prev x mem
  refine ⟨by simpa [install] using prev.size,?_⟩
  intro i
  by_cases hit : x.1 = i ∧ i < fs.size
  · obtain ⟨rfl,inside⟩ := hit
    rw [getElem!_pos (install fs x) _ (by simpa [install] using inside)]
    simp only [install,Array.set!_eq_setIfInBounds,Array.getElem_setIfInBounds_self]
    apply describes
    simpa [means,CallInventory.value_eq_join] using facts x mem
  by_cases inside : i < fs.size
  · have ne : x.1 ≠ i := fun eq => hit ⟨eq,inside⟩
    simpa [install,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne ne]
      using prev.slot i
  · rw [getElem!_neg (install fs x) i (by simpa [install] using inside)]
    trivial

end Vive.Compiler.Optimization.Tags
