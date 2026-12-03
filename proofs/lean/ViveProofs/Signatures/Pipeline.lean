-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Signatures.Inventory
import ViveProofs.Signatures.Modules
import ViveProofs.Signatures.Order

namespace ViveProofs.Signatures
open Lean Vive.Surface Vive.Surface.Package Vive.Surface.Driver

/-- The identity picks the root package from all the checked modules. -/
inductive Catalog (identity : String) (entry : Option String) : List Interface → List SignatureInfo → Prop
  | nil : Catalog identity entry [] []
  | skip (external : m.package ≠ identity) (rest : Catalog identity entry ms rs) : Catalog identity entry (m::ms) rs
  | keep (root : m.package = identity) (inv : Inventory m entry rows) (rest : Catalog identity entry ms rs) :
      Catalog identity entry (m::ms) (rows ++ rs)

private theorem fold_iff (modules : List Interface) (init out : Array SignatureInfo) :
    modules.foldlM (appendSignatures identity entry) init = .ok out ↔
      ∃ rows, Catalog identity entry modules rows ∧ out.toList = init.toList ++ rows := by
  induction modules generalizing init with
  | nil =>
    constructor
    · intro ok; cases ok; exact ⟨[], .nil, by simp⟩
    · rintro ⟨_,cat,eq⟩
      cases cat
      have : out = init := by simpa using eq
      cases this
      rfl
  | cons m ms ih =>
    rw [List.foldlM_cons]
    constructor
    · intro pass
      obtain ⟨stage,left,right⟩ := Vive.Core.Result.bind_ok pass
      by_cases same : m.package = identity
      · obtain ⟨first,one,eq⟩ := (append_iff same).mp left
        obtain ⟨rs,cat,end_⟩ := (ih stage).mp right
        exact ⟨_,.keep same one cat,by simp [end_,eq]⟩
      · rw [outside same] at left
        cases left
        obtain ⟨rs,cat,eq⟩ := (ih _).mp right
        exact ⟨_,.skip same cat,eq⟩
    · rintro ⟨_,cat,eq⟩
      cases cat with
      | skip other tail =>
        rw [outside other]
        exact (ih init).mpr ⟨_,tail,eq⟩
      | @keep _ first rs _ same one tail =>
        let stage := (init.toList ++ first).toArray
        have left : appendSignatures identity entry init m = .ok stage := (append_iff same).mpr ⟨_,one,rfl⟩
        rw [left]
        exact (ih stage).mpr ⟨_,tail,by simpa [stage] using eq⟩

theorem gather_iff {modules : List Interface} :
    modules.foldlM (appendSignatures identity entry) #[] = .ok out ↔ Catalog identity entry modules out.toList := by
  simp [fold_iff]

def Exposed (identity : String) (modules : List Interface) (row : SignatureInfo) : Prop :=
  ∃ m ∈ modules, m.package = identity ∧ Published m row

theorem Catalog.mem (c : Catalog pkg e ms rows) : r ∈ rows ↔ Exposed pkg ms r := by
  induction c with
  | nil => simp [Exposed]
  | skip outside _ ih => simpa [Exposed, outside, or_and_right, exists_or] using ih
  | keep same inv _ ih => simp [List.mem_append, inv.mem, ih, Exposed, same, or_and_right, exists_or]

/-- Check every map entry, then project only the selected package. -/
def Admissible (pkg : String) (logical : Json) (entry : Option String) : Prop :=
  ∃ ms rs, Snapshot logical ms ∧ Catalog pkg entry ms rs ∧ requested entry rs

theorem admits_iff : (callableSignatures pkg logical e).isOk ↔ Admissible pkg logical e := by
  constructor
  · intro ok
    cases val : callableSignatures pkg logical e with
    | error msg => rw [val] at ok; contradiction
    | ok j =>
      obtain ⟨ms,modules,ok⟩ := Vive.Core.Result.bind_ok val
      obtain ⟨rs,rows,report⟩ := Vive.Core.Result.bind_ok ok
      refine ⟨_,_,modules_iff.mp modules,gather_iff.mp rows,?_⟩
      cases e with
      | none => simp [requested]
      | some n =>
        by_cases h : requested (some n) rs.toList
        · exact h
        obtain ⟨_,err⟩ := missing (path := pkg) h
        rw [err] at report
        contradiction
  · rintro ⟨ms,rs,snap,cat,req⟩
    unfold callableSignatures
    rw [modules_iff.mpr snap]
    change ((ms.foldlM (appendSignatures pkg e) #[] >>= signatureReport pkg e)).isOk
    rw [(gather_iff (out := rs.toArray)).mpr cat]
    change (signatureReport pkg e rs.toArray).isOk
    obtain ⟨_,_,_,ok⟩ := (report_iff pkg e rs.toArray).mpr req
    rw [ok]
    rfl

theorem report_rows (h : callableSignatures pkg logical entry = .ok json) :
    ∃ ms ordered, Snapshot logical ms ∧ Sorted ordered ∧ json = encode ordered ∧
      ∀ i, i ∈ ordered ↔ Exposed pkg ms i ∧ (entry = none ∨ entry = some i.name) := by
  obtain ⟨ms,rs,snap,cat,req⟩ := admits_iff.mp (by rw [h]; rfl)
  obtain ⟨ys,sorted,perm,report⟩ := (report_iff pkg entry rs.toArray).mpr req
  unfold callableSignatures at h
  rw [modules_iff.mpr snap] at h
  change (ms.foldlM (appendSignatures pkg entry) #[] >>= signatureReport pkg entry) = .ok json at h
  rw [(gather_iff (out := rs.toArray)).mpr cat] at h
  have js : json = encode ys := Except.ok.inj (h.symm.trans report)
  exact ⟨ms,ys,snap,sorted,js,fun i => by rw [perm.mem_iff, mem_selected, cat.mem]⟩

end ViveProofs.Signatures
