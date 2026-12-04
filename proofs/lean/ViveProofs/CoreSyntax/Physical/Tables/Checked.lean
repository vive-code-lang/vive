-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Tables.Procedure

/-! A checked literal table has a nonempty bounded number
    of entries, each representable at the declared width.
    Source table construction establishes both properties. -/
namespace ViveProofs.CoreSyntax.Physical.Tables
open Vive.Core (WordTable Result)
open Vive.Core.WordTable (maxWord)
open Vive.Core.TableSpec (maxCount checkCount)

def Ready (t : WordTable) :=
  0 < t.words.size ∧ t.words.size ≤ maxCount ∧ ∀ i ∈ t.words.toList, Fits t.width i

private def step (t : WordTable) (i : Nat) (_ : Unit) : Result (ForInStep Unit) := do
  if t.words[i]! > maxWord t.width then throw s!"table entry {i} does not fit in u{t.width.bits}"
  return .yield ()

private theorem scan (xs : List Nat) (t : WordTable) :
    forIn xs () (step t) = .ok () ↔ ∀ i ∈ xs, Fits t.width t.words[i]! := by
  induction xs with
  | nil => simp [pure,Except.pure]
  | cons i xs ih =>
    rw [List.forIn_cons,List.forall_mem_cons,fits_iff,←ih]
    by_cases bad : t.words[i]! > maxWord t.width <;>
      simp only [step,bad,↓reduceIte,bind,Except.bind,throw,pure,Except.pure,not_true_eq_false,not_false_eq_true,
        true_and,false_and,reduceCtorEq]

private theorem indexed (t : WordTable) :
    (∀ i < t.words.size, Fits t.width t.words[i]!) ↔ ∀ v ∈ t.words.toList, Fits t.width v := by
  constructor
  · intro h v m
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp m
    have inside : i < t.words.size := by simpa using lt
    have val := h i inside
    rw [getElem!_pos t.words i inside] at val
    simpa using val
  · intro h i lt
    rw [getElem!_pos t.words i lt]
    exact h _ (Array.mem_toList_iff.mpr (Array.getElem_mem lt))

theorem check_iff (t : WordTable) : t.check = .ok () ↔ Ready t := by
  unfold WordTable.check Ready
  change (do checkCount t.words.size; forIn ([:t.words.size] : Std.Range) () (step t); return ()) = .ok () ↔ _
  rw [Std.Range.forIn_eq_forIn_range',←indexed]
  have unique (x : Result Unit) : (∃ u, x = .ok u) ↔ x = .ok () := ⟨fun ⟨_,h⟩ => h,fun h => ⟨(),h⟩⟩
  simp only [Header.bind_iff,pure,Except.pure,and_true,exists_and_right,unique,scan]
  simp [List.mem_range',Std.Range.size,checkCount,pure,Except.pure,throw,and_assoc]

theorem Contents.check (c : Contents t lines) : t.check = .ok () :=
  (check_iff t).mpr ⟨c.2.1,c.2.2,fun _ m => c.1.fits m⟩

end ViveProofs.CoreSyntax.Physical.Tables
