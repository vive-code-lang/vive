-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Signature

namespace ViveProofs.Signatures
open Lean Vive.Surface Vive.Surface.Package Vive.Surface.Driver

/-- Restrict the report to the requested qualified name, if supplied. -/
def selected (entry : Option String) (rows : List SignatureInfo) :=
  rows.filter (fun r => entry.all (· == r.name))

theorem mem_selected : i ∈ selected entry rows ↔ i ∈ rows ∧ (entry = none ∨ entry = some i.name) := by
  cases entry <;> simp [selected]

private def order (rows : List SignatureInfo) := rows.mergeSort (·.name ≤ ·.name)

def Sorted (rows : List SignatureInfo) := rows.Pairwise (fun a b => a.name ≤ b.name)

private theorem sorted (rows : List SignatureInfo) : Sorted (order rows) := by
  have trans (a b c : SignatureInfo) : decide (a.name ≤ b.name) → decide (b.name ≤ c.name) →
      decide (a.name ≤ c.name) := by
    simp only [decide_eq_true_eq]
    exact String.le_trans
  have total (a b : SignatureInfo) : (decide (a.name ≤ b.name) || decide (b.name ≤ a.name)) := by
    simpa using String.le_total a.name b.name
  simpa [Sorted, order] using List.sorted_mergeSort trans total rows

private theorem perm (rows : List SignatureInfo) : (order rows).Perm rows :=
  List.mergeSort_perm rows _

def encode (rows : List SignatureInfo) := Json.mkObj [("signatures",.arr (rows.toArray.map SignatureInfo.report))]

def requested (entry : Option String) (rows : List SignatureInfo) : Prop :=
  ∀ n, entry = some n → ∃ r ∈ rows, r.name = n

private theorem empty_iff (name : String) (rows : Array SignatureInfo) :
    (rows.filter (fun r => (some name).all (· == r.name))).isEmpty ↔
      ¬ requested (some name) rows.toList := by
  simp [requested]
  exact ⟨fun h x hx => Ne.symm (h x hx), fun h x hx => Ne.symm (h x hx)⟩

theorem missing (h : ¬ requested (some name) rows.toList) :
    ∃ message, signatureReport path (some name) rows = failAt path (Site.atPosition 1 1) "S_SIGNATURE" message := by
  simp only [signatureReport, (empty_iff ..).2 h, ↓reduceIte]
  exact ⟨_,rfl⟩

private theorem report (rows : Array SignatureInfo) (ok : requested entry rows.toList) :
    signatureReport path entry rows = .ok (encode (order (selected entry rows.toList))) := by
  cases entry with
  | none => simp [signatureReport, encode, order, selected]; rfl
  | some n =>
    have hn : ¬(rows.filter (fun r => (some n).all (· == r.name))).isEmpty := by
      rw [empty_iff]
      exact fun no => no ok
    simp only [signatureReport, if_neg hn, pure_bind, Array.toList_filter]
    rfl

/-- Every result contains the requested rows in qualified name order, with
    the original multiplicities. Selection succeeds exactly when the requested
    name exists, and the unfiltered query may return an empty inventory. -/
theorem report_iff (path : String) (entry : Option String) (rows : Array SignatureInfo) :
    (∃ ordered, Sorted ordered ∧ ordered.Perm (selected entry rows.toList) ∧
      signatureReport path entry rows = .ok (encode ordered)) ↔ requested entry rows.toList := by
  constructor
  · rintro ⟨_,_,_,ok⟩
    cases entry with
    | none => simp [requested]
    | some n =>
      by_cases h : requested (some n) rows.toList
      · exact h
      obtain ⟨_,err⟩ := missing (path := path) h
      rw [err] at ok
      contradiction
  · intro h
    exact ⟨_, sorted _, perm _, report rows h⟩

/-- Sorting eliminates differences in enumeration order for unique names. -/
theorem report_congr {a b : Array SignatureInfo}
    (ok : requested entry a.toList) (ok' : requested entry b.toList)
    (same : (selected entry a.toList).Perm (selected entry b.toList))
    (unique : ∀ x y, x ∈ selected entry a.toList → y ∈ selected entry b.toList → x.name = y.name → x = y) :
    signatureReport path entry a = signatureReport path' entry b := by
  rw [report a ok, report b ok']
  congr 2
  let xs := selected entry a.toList
  let ys := selected entry b.toList
  refine List.Perm.eq_of_sorted ?_ (sorted xs) (sorted ys) ((perm xs).trans (same.trans (perm ys).symm))
  exact fun x y hx hy le ge => unique x y ((perm xs).mem_iff.mp hx) ((perm ys).mem_iff.mp hy) (String.le_antisymm le ge)

end ViveProofs.Signatures
