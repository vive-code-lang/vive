-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Guards.Shape
import Vive.Compiler.Package.Refinements

namespace ViveProofs.Scheduling.Lexical.Host.Guards

open Vive.Compiler.Package (WordContract)

private theorem accepts (r : WordContract) (values : Array (Option UInt64)) :
    r.accepts values ↔
      ((∀ g ∈ r.guards, values[g.1]?.join = some g.2.toUInt64) →
        ∃ v, values[r.slot]?.join = some v ∧ r.contains v.toNat v.toNat) := by
  obtain ⟨edge,slot,low,high,wraps,gs⟩ := r
  induction gs with
  | nil =>
    cases h : values[slot]?.bind id <;> simp [Id.run,WordContract.accepts,h,WordContract.contains]
  | cons g gs ih =>
    obtain ⟨j,t⟩ := g
    by_cases h : values[j]?.bind id = some (UInt64.ofNat t)
    · simpa [WordContract.accepts,List.forIn_cons,h,WordContract.contains] using ih
    · simp [Id.run,WordContract.accepts,List.forIn_cons,h]

private def enabled (slots : List Bool) (i : Nat) (v : Formula) := if slots[i]? = some true then v else .no

private theorem enabled_iff (xs : Raw) (i : Nat) (f : Formula) :
    (enabled (mask xs) i f).holds (word xs) ↔
      ∃ v, xs[i]?.join = some v ∧ f.holds (word xs) := by
  rcases h : xs[i]? with _|(_|v) <;> simp [enabled,mask,h,Formula.holds]

private def equal (i : Nat) (n : UInt64) := (Formula.lt i n.toNat).neg.both (Formula.lt i (n.toNat+1))

private theorem equal_iff : (equal i n).holds ws ↔ ws i = n := by
  simp only [equal,Formula.both_holds,Formula.lt_holds,Formula.neg_holds]
  constructor
  · intro h; apply UInt64.toNat_inj.mp; omega
  · intro h; simp [h]

private def tag (mask : List Bool) (g : Nat × Nat) := enabled mask g.1 (equal g.1 g.2.toUInt64)

private theorem tag_iff (g : Nat × Nat) (xs : Raw) :
    (tag (mask xs) g).holds (word xs) ↔ xs[g.1]?.join = some g.2.toUInt64 := by
  rw [tag,enabled_iff,equal_iff]
  cases h : xs[g.1]?.join <;> simp only [word,h,Option.getD_some] <;> simp

private def range (r : WordContract) :=
  let above := (Formula.lt r.slot r.low).neg
  let below := Formula.lt r.slot (r.high+1)
  if r.wraps then below.either above else above.both below

private theorem range_iff (r : WordContract) : (range r).holds ws ↔ r.contains (ws r.slot).toNat (ws r.slot).toNat := by
  cases h : r.wraps <;> simp [range,h,WordContract.contains] <;> omega

private def value (slots : List Bool) (r : WordContract) := enabled slots r.slot (range r)

private theorem value_iff (r : WordContract) (xs : Raw) :
    (value (mask xs) r).holds (word xs) ↔ ∃ v, xs[r.slot]?.join = some v ∧ r.contains v.toNat v.toNat := by
  rw [value,enabled_iff,range_iff]
  cases h : xs[r.slot]?.join <;> simp only [word,h,Option.getD_some] <;> simp

private def contract (slots : List Bool) (r : WordContract) :=
  ((Formula.all (tag slots) r.guards).neg).either (value slots r)

private theorem contract_iff (r : WordContract) (xs : Raw) :
    (contract (mask xs) r).holds (word xs) ↔ r.accepts xs.toArray := by
  simp only [contract,Formula.either_holds,Formula.neg_holds,Formula.all_holds,tag_iff,value_iff,accepts,List.getElem?_toArray]
  classical
  constructor
  · exact fun h yes => h.resolve_left (· yes)
  · intro h
    by_cases ok : ∀ g ∈ r.guards, xs[g.1]?.join = some g.2.toUInt64
    · exact .inr (h ok)
    · exact .inl ok

def entry (ranges : List WordContract) (slots : List Bool) := Formula.all (contract slots) ranges

theorem entry_iff (ranges : List WordContract) (xs : Raw) :
    (entry ranges (mask xs)).holds (word xs) ↔ ranges.all (·.accepts xs.toArray) := by
  simp [entry,contract_iff]

end ViveProofs.Scheduling.Lexical.Host.Guards
