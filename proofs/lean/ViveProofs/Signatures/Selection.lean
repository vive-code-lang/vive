-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Signatures.Visibility
import ViveProofs.Signatures.DecodeRequired
import ViveProofs.Signatures.Pipeline
import ViveProofs.Signatures.Metadata

namespace ViveProofs.Signatures
open Lean Vive.Surface Vive.Surface.Package Vive.Surface.Driver

theorem Snapshot.coherent (h : Snapshot logical ms) (m : Interface) (member : m ∈ ms) : Coherent m := by
  obtain ⟨_,_,ok⟩ := h
  obtain ⟨_,_,read⟩ := ok.origin member
  exact Signatures.coherent read

/-- Explicit requests must refer to a public logical name of the root package. -/
def Allowed (pkg : String) (entry : Option String) (ms : List Interface) : Prop :=
  ∀ m ∈ ms, m.package = pkg → ¬ PhysicalOnly m entry ∧ ¬ Hidden m entry

theorem allowed_iff (known : ∀ m ∈ ms, Coherent m) : Allowed pkg entry ms ↔ ∃ rows, Catalog pkg entry ms rows := by
  induction ms with
  | nil => exact ⟨fun _ => ⟨_,.nil⟩,fun _ => by simp [Allowed]⟩
  | cons m ms ih =>
    have h := known m List.mem_cons_self
    have rest := ih (fun n hn => known n (List.mem_cons_of_mem _ hn))
    constructor
    · intro active
      obtain ⟨rs,tail⟩ := rest.mp (fun n hn => active n (List.mem_cons_of_mem _ hn))
      by_cases same : m.package = pkg
      · obtain ⟨_,ok⟩ := (inventory_available h).mpr (active m List.mem_cons_self same)
        exact ⟨_,.keep same ok tail⟩
      · exact ⟨_,.skip same tail⟩
    · rintro ⟨_,all⟩ n hn eq
      cases all with
      | skip other tail =>
        rcases List.mem_cons.mp hn with rfl | later
        · contradiction
        · exact rest.mpr ⟨_,tail⟩ _ later eq
      | keep same inv tail =>
        rcases List.mem_cons.mp hn with rfl | later
        · exact (inventory_available h).mp ⟨_,inv⟩
        · exact rest.mpr ⟨_,tail⟩ _ later eq

def Available (pkg : String) (entry : Option String) (ms : List Interface) : Prop :=
  ∀ name, entry = some name → ∃ i, Exposed pkg ms i ∧ i.name = name

theorem Catalog.available (h : Catalog pkg entry ms rows) : Available pkg entry ms ↔ requested entry rows := by
  simp only [Available, requested, h.mem]

/-- Complete decision criterion on the logical JSON map supplied by package
    admission. All inputs must decode with their original module identities.
    A named request selects an exposed logical declaration and must pass the
    explicit visibility and physical-only checks in every root module. -/
theorem query_iff : (callableSignatures pkg logical entry).isOk ↔
    ∃ ms, Snapshot logical ms ∧ Allowed pkg entry ms ∧ Available pkg entry ms := by
  rw [admits_iff]
  constructor
  · rintro ⟨ms,rs,snap,cat,req⟩
    exact ⟨ms,snap,(allowed_iff snap.coherent).mpr ⟨_,cat⟩,cat.available.mpr req⟩
  · rintro ⟨ms,snap,allowed,have_⟩
    obtain ⟨rows,cat⟩ := (allowed_iff snap.coherent).mp allowed
    exact ⟨ms,rows,snap,cat,cat.available.mp have_⟩

theorem all_iff (pkg : String) (logical : Json) :
    (callableSignatures pkg logical none).isOk ↔ ∃ ms, Snapshot logical ms := by
  simp [query_iff, Allowed, Available, Hidden, PhysicalOnly]

/-- Missing and unqualified names that pass the explicit visibility checks
    are diagnosed at the root identity. -/
theorem unknown (snap : Snapshot logical ms) (allowed : Allowed identity (some name) ms)
    (absent : ¬ Available identity (some name) ms) :
    ∃ message, callableSignatures identity logical (some name) =
      failAt identity (Site.atPosition 1 1) "S_SIGNATURE" message := by
  obtain ⟨rows,cat⟩ := (allowed_iff snap.coherent).mp allowed
  unfold callableSignatures
  rw [modules_iff.mpr snap]
  change ∃ message : String, (ms.foldlM (appendSignatures identity (some name)) #[] >>= signatureReport identity (some name)) = _
  rw [(gather_iff (out := rows.toArray)).mpr cat]
  exact missing (rows := rows.toArray) (fun h => absent (cat.available.mpr h))

end ViveProofs.Signatures
