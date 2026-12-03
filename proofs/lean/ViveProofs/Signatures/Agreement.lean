-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Signatures.Names

namespace ViveProofs.Signatures
open Lean Vive.Surface Vive.Surface.Package Vive.Surface.Driver

def Target (pkg : String) (ms : List Interface) (entry : Option String) (r : SignatureInfo) :=
  Exposed pkg ms r ∧ (entry = none ∨ entry = some r.name)

private theorem Unique.excludes (hs : Unique (x::xs)) {z : SignatureInfo} (member : z ∈ xs) : x.name ≠ z.name := by
  have hx : x.name ∉ xs.map SignatureInfo.name := (List.nodup_cons.mp hs).1
  intro eq
  exact hx (List.mem_map.mpr ⟨z,member,eq.symm⟩)

private theorem ordered_eq {xs ys : List SignatureInfo} (a : Sorted xs) (b : Sorted ys)
    (c : Unique xs) (d : Unique ys) (mem : ∀ i, i ∈ xs ↔ i ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact (List.not_mem_nil ((mem y).mpr List.mem_cons_self)).elim
  | cons x xs ih =>
    have hx := (mem x).mp List.mem_cons_self
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have hy := (mem y).mpr List.mem_cons_self
      by_cases ne : x ≠ y
      · have tx : x ∈ ys := (List.mem_cons.mp hx).resolve_left ne
        have ty : y ∈ xs := (List.mem_cons.mp hy).resolve_left ne.symm
        exact (c.excludes ty (String.le_antisymm ((List.pairwise_cons.mp a).1 y ty)
          ((List.pairwise_cons.mp b).1 x tx))).elim
      have eq : x = y := by simpa using ne
      subst y
      congr 1
      apply ih (List.pairwise_cons.mp a).2 (List.pairwise_cons.mp b).2
        (List.nodup_cons.mp c).2 (List.nodup_cons.mp d).2
      intro i
      by_cases same : i = x
      · subst i
        exact iff_of_false (fun v => c.excludes v rfl) (fun v => d.excludes v rfl)
      · simpa [same] using mem i

private theorem ready (snap : Snapshot logical ms) (pass : callableSignatures pkg logical entry = .ok j) :
    Allowed pkg entry ms ∧ Available pkg entry ms := by
  obtain ⟨_,checked,accept⟩ := query_iff.mp (by rw [pass]; rfl)
  cases Except.ok.inj ((modules_iff.mpr checked).symm.trans (modules_iff.mpr snap))
  exact accept

theorem sorted_rows (snap : Snapshot logical ms) (allowed : Allowed pkg entry ms)
    (available : Available pkg entry ms) (distinct : (names pkg ms).Nodup) :
    ∃ rows, callableSignatures pkg logical entry = .ok (encode rows) ∧ Sorted rows ∧ Unique rows ∧
      ∀ r, r ∈ rows ↔ Target pkg ms entry r := by
  obtain ⟨rs,cat⟩ := (allowed_iff snap.coherent).mp allowed
  obtain ⟨rows,order,perm,show_⟩ := (report_iff pkg entry rs.toArray).mpr (cat.available.mp available)
  refine ⟨rows, ?_, order, cat.unique snap distinct perm, ?_⟩
  · unfold callableSignatures
    rw [modules_iff.mpr snap]
    change (ms.foldlM (appendSignatures pkg entry) #[] >>= signatureReport pkg entry) = _
    rw [(gather_iff (out := rs.toArray)).mpr cat]
    exact show_
  · intro r; rw [Target, perm.mem_iff, mem_selected, cat.mem]

/-- Given two decoded logical headers with unambiguous names, agreement on
    requested public metadata suffices for agreement of successful reports.
    The source bodies, module order, and unrelated members can differ. -/
theorem visible_agreement (source : Snapshot a xs) (archive : Snapshot b ys)
    (allowed : Allowed pkg e ys) (sx : (names pkg xs).Nodup) (sy : (names pkg ys).Nodup)
    (same : ∀ i, Target pkg xs e i ↔ Target pkg ys e i)
    (ok : callableSignatures pkg a e = .ok j) : callableSignatures pkg b e = .ok j := by
  obtain ⟨allow,select⟩ := ready source ok
  have available : Available pkg e ys := by
    intro n hn
    obtain ⟨r,decl,rfl⟩ := select n hn
    exact ⟨r, ((same r).mp ⟨decl,.inr hn⟩).1,rfl⟩
  obtain ⟨ls,rep₁,lt₁,un₁,mem₁⟩ := sorted_rows source allow select sx
  obtain ⟨rs,rep₂,lt₂,un₂,mem₂⟩ := sorted_rows archive allowed available sy
  have eq := ordered_eq lt₁ lt₂ un₁ un₂ (fun i => (mem₁ i).trans ((same i).trans (mem₂ i).symm))
  rw [←eq] at rep₂
  exact rep₂.trans (rep₁.symm.trans ok)

/-- A qualified request for a visible, unambiguous source callable yields
    one row with exactly its compact metadata. -/
theorem single_report (snap : Snapshot logical ms) (distinct : (names pkg ms).Nodup)
    (known : Exposed pkg ms i) (allow : Allowed pkg (some i.name) ms) :
    callableSignatures pkg logical (some i.name) = .ok (encode [i]) := by
  have avail : Available pkg (some i.name) ms := by
    intro n eq
    exact ⟨i, known, Option.some.inj eq⟩
  obtain ⟨rs,rep,_,unique,mem⟩ := sorted_rows snap allow avail distinct
  have here : i ∈ rs := (mem i).mpr ⟨known,.inr rfl⟩
  have named (r) (hr : r ∈ rs) : i.name = r.name := by simpa using ((mem r).mp hr).2
  cases rs with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => cases List.mem_singleton.mp here; exact rep
    | cons y ys =>
      have eq := (named x List.mem_cons_self).symm.trans (named y (by simp))
      exact (unique.excludes List.mem_cons_self eq).elim

end ViveProofs.Signatures
