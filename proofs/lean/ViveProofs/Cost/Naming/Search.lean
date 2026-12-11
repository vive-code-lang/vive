-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas
import Vive.Surface.NameSupply
import ViveProofs.Wire.Decimal

/-! The numbered-name reader stops at the least free index. A finite name supply bounds the exact retries. -/
namespace ViveProofs.Cost.Naming

open Vive Vive.Surface.NameSupply

theorem serial (same : candidate stem a = candidate stem b) : a = b := by
  have e : stem.toList ++ (toString a).toList = stem.toList ++ (toString b).toList := congrArg String.toList same
  have t : toString a = toString b := congrArg String.mk (List.append_cancel_left e)
  have parse (k) : (toString k).toNat? = some k := (Wire.Numeral.rendered k).parse
  exact Option.some.inj ((parse a).symm.trans ((congrArg String.toNat? t).trans (parse b)))

inductive Search (used : String→Bool) (stem : String) : Nat → Nat → Prop where
  | here (vacant : used (candidate stem i) = false) : Search used stem i i
  | next (taken : used (candidate stem i)) (rest : Search used stem (i+1) final_) : Search used stem i final_

theorem Search.result (visit : Search used stem start stop) : first used stem start = (stop,candidate stem stop) := by
  induction visit with
  | here free => rw [first,free]; rfl
  | next occupied _ ih => rw [first,occupied]; exact ih

theorem Search.mono (visit : Search used stem start stop) : start ≤ stop := by induction visit <;> omega

theorem Search.fresh (visit : Search used stem start stop) : used (candidate stem stop) = false := by
  induction visit <;> assumption

theorem Search.minimal (visit : Search used stem start stop) (past : start ≤ k) (earlier : k < stop) :
    used (candidate stem k) := by
  induction visit with
  | here _ => omega
  | @next i j taken _ ih =>
    by_cases eq : k = i
    · rw [eq]; exact taken
    exact ih (by omega) earlier

theorem least (bound : start ≤ stop) (vacant : used (candidate stem stop) = false)
    (occupied : ∀ k, start ≤ k → k < stop → used (candidate stem k) = true) : Search used stem start stop := by
  generalize e : stop - start = n
  induction n generalizing start with
  | zero =>
    have eq : start = stop := by omega
    rw [eq]; exact .here vacant
  | succ n ih =>
    refine .next (occupied _ (by omega) (by omega)) (ih (by omega) (fun k h=>occupied k (by omega)) (by omega))

def Supply (used : String→Bool) (stem : String) (start : Nat) (names : List String) :=
  ∀ i, start ≤ i → used (candidate stem i) → candidate stem i ∈ names

theorem Supply.drop (h : Supply used stem i names) :
    Supply used stem (i+1) (names.erase (candidate stem i)) := by
  intro j hj got
  have ne : candidate stem j ≠ candidate stem i := by intro h; have := serial h; omega
  exact (List.mem_erase_of_ne ne).mpr (h j (by omega) got)

/-- A collision advances the serial, so it consumes a different
    reserved name. No bound on the initial serial is needed. -/
theorem finite (cover : Supply used stem start names) :
    ∃ stop, Search used stem start stop ∧ stop ≤ start + names.length := by
  generalize e : names.length = size
  induction size using Nat.strongRecOn generalizing names start with
  | ind k ih =>
    cases hit : used (candidate stem start) with
    | false => exact ⟨_,.here hit,by omega⟩
    | true =>
      have take_ := cover _ (Nat.le_refl _) hit
      have shorter := List.length_erase_of_mem take_
      have pos : names.length > 0 := List.length_pos_of_mem take_
      obtain ⟨j,done_,le_⟩ := ih ((names.erase (candidate stem start)).length) (by omega) cover.drop rfl
      exact ⟨j,.next hit done_,by omega⟩

theorem chosen (cover : Supply used stem start names) :
    let (j,s) := first used stem start
    Search used stem start j ∧ s = candidate stem j ∧ j ≤ start + names.length := by
  obtain ⟨j,found,bound⟩ := finite cover
  rw [found.result]
  exact ⟨found,rfl,bound⟩

abbrev Inventory := Std.HashSet String

theorem covered (xs : Inventory) : Supply xs.contains stem start xs.toList := by
  intro _ _ hit
  exact Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr hit)

theorem naming (names : Inventory) (stem : String) (start : Nat) :
    let (stop,n) := first names.contains stem start
    Search names.contains stem start stop ∧ n = candidate stem stop ∧ n ∉ names ∧ stop ≤ start + names.size := by
  obtain ⟨k,tr,le_⟩ := finite (covered (stem:=stem) (start:=start) names)
  rw [tr.result]
  exact ⟨tr,rfl,by simp [Std.HashSet.mem_iff_contains,tr.fresh],by simpa using le_⟩

end ViveProofs.Cost.Naming
