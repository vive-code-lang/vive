-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Promises.Report

namespace ViveProofs.Packages.Contracts
open Lean Vive.Core Vive.Compiler.Package
open Promises (Published)

def PublicMember (u : Public) (keys : Keys) (p : Published) := p ∈ u ∧ Selected keys p.name

def Issued (u : Public) (keys : Keys) (name : String) (value : Json) :=
  ∃ p, PublicMember u keys p ∧ p.name = name ∧ Promises.offer p.worker p.shape = value

variable {u : Public} {report : Json} {keys : Keys} {n : String} {m a b : Published}

theorem exposed_iff (m : Published) : m ∈ u.filter (exposed keys) ↔ PublicMember u keys m := by
  simp [exposed,selected,PublicMember]

private theorem distinct_keys {xs : Public} (unique : (xs.map Published.name).Nodup)
    (a' : a ∈ xs) (b' : b ∈ xs) (same : a.name = b.name) : a = b := by
  induction xs with
  | nil => cases a'
  | cons m xs ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp a' with rfl|ma <;> rcases List.mem_cons.mp b' with rfl|mb
    · rfl
    · exact (unique.1 (List.mem_map.mpr ⟨b,mb,same.symm⟩)).elim
    · exact (unique.1 (List.mem_map.mpr ⟨a,ma,same⟩)).elim
    · exact ih unique.2 ma mb

namespace Report
variable (h : Report u keys report)
include h

theorem valid : Wire.Object.Valid report := by rw [h.data]; exact Wire.Object.valid _

theorem distinct (ma : PublicMember u keys a) (mb : PublicMember u keys b) (same : a.name = b.name) : a = b := by
  have names := h.unique
  simp only [offers,List.map_map] at names
  exact distinct_keys names ((exposed_iff _).mpr ma) ((exposed_iff _).mpr mb) same

theorem lookup : report.getObjVal? n = .ok value ↔ Issued u keys n value := by
  rw [h.data,Wire.Object.field h.unique]
  simp only [offers,declaration,List.mem_map,exposed_iff,Prod.mk.injEq,Issued]

theorem row : (n,value) ∈ Wire.Object.rows report ↔ Issued u keys n value :=
  (Wire.Object.get h.valid).symm.trans h.lookup

theorem member (hit : PublicMember u keys m) :
    (m.name,Promises.offer m.worker m.shape) ∈ Wire.Object.rows report :=
  h.row.mpr ⟨m,hit,rfl,rfl⟩

theorem selected (row : (n,value) ∈ Wire.Object.rows report) : Selected keys n := by
  obtain ⟨_,hit,rfl,_⟩ := h.row.mp row
  exact hit.2

theorem requested (m : n ∈ keys.getD []) : ∃ value, (n,value) ∈ Wire.Object.rows report := by
  have found := (contains _ _).mpr (h.needed m)
  rw [←h.data] at found
  cases eq : report.getObjVal? n with
  | error e => rw [eq] at found; contradiction
  | ok v => exact ⟨v,(Wire.Object.get h.valid).mp eq⟩

theorem exactly (which : keys = some ks) : n ∈ (Wire.Object.rows report).map Prod.fst ↔ n ∈ ks := by
  constructor
  · intro hit
    obtain ⟨⟨k,v⟩,row,rfl⟩ := List.mem_map.mp hit
    exact h.selected row _ which
  · intro m
    obtain ⟨v,hit⟩ := h.requested (n := n) (by simpa [which] using m)
    exact List.mem_map.mpr ⟨_,hit,rfl⟩

end Report
end ViveProofs.Packages.Contracts
