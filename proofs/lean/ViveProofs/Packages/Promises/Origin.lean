-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Promises.Report

/-! Recover a typed public declaration from each contract field and
    identify the original module that supplied each numeric scheme. -/
namespace ViveProofs.Packages.Contracts
open Lean Vive.Core Vive.Compiler.Package
open Vive.Surface.Package (SourceScheme Interface)

def PublicMember (u : Public) (keys : Keys) (m : Member) := m ∈ u.members ∧ m.signature.isPrivate = false ∧ Selected keys (nameOf m)

def layout (u : Public) (keys : Keys) (modules : Modules) (m : Member) :=
  (inventory u (want keys) modules).shapes[m.signature.name]?

def Revealed (keys : Keys) (modules : Modules) (n : String) (s : SourceScheme) :=
  (modules.flatMap (schemes (want keys))).reverse.lookup n = some s

def Issued (u : Public) (keys : Keys) (modules : Modules) (n : String) (value : Json) :=
  (∃ m, PublicMember u keys m ∧ nameOf m = n ∧ Promises.offer m (layout u keys modules m) = value) ∨
  (∃ scheme, Revealed keys modules n scheme ∧ Promises.schemeOffer scheme = value)

variable {u : Public} {logical report : Json} {keys : Keys} {modules : Modules} {n : String}
  {m a b : Member} {s : SourceScheme}

private theorem lookup_mem {xs : List (String × α)} (hit : xs.reverse.lookup n = some v) : (n,v) ∈ xs := by
  obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  apply List.mem_reverse.mp
  rw [eq]; simp

theorem Revealed.origin (r : Revealed keys modules n s) :
    ∃ m ∈ modules, ∃ name, m.schemes[name]? = some s ∧ n = m.name ++ "." ++ name ∧ Selected keys n :=
  (scheme_name modules).mp (lookup_mem r)

private theorem joined {xs ys : Wire.Object.Fields} (fresh : Fresh xs ys) :
    (Json.mkObj (xs ++ ys)).getObjVal? n = .ok value ↔ (n,value) ∈ ys ∨ xs.reverse.lookup n = some value := by
  have eq : (n,value) ∈ ys ↔ ys.reverse.lookup n = some value :=
    (Wire.Object.field fresh.1).symm.trans Wire.Object.lookup
  rw [eq,Wire.Object.lookup,List.reverse_append,List.lookup_append]
  cases r : ys.reverse.lookup n with
  | none => simp
  | some item =>
    have miss : n ∉ xs.map Prod.fst := fresh.2 _ (List.mem_map.mpr ⟨_,lookup_mem r,rfl⟩)
    have not_ : xs.reverse.lookup n ≠ some value := fun hit => miss (List.mem_map.mpr ⟨_,lookup_mem hit,rfl⟩)
    simp [not_]

private theorem transform (xs : List (String × SourceScheme)) :
    (offers xs).lookup n = (xs.lookup n).map Promises.schemeOffer := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    rcases row with ⟨k,s⟩
    cases eq : n == k <;> simp [List.lookup,eq,offers] at *; assumption

theorem exposed_iff (m : Member) : m ∈ u.members.filter (exposed keys) ↔ PublicMember u keys m := by
  simp [exposed,selected,PublicMember]

private theorem distinct_keys {xs : List Member} (unique : (xs.map nameOf).Nodup)
    (a' : a ∈ xs) (b' : b ∈ xs) (same : nameOf a = nameOf b) : a = b := by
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
variable (h : Report u logical keys modules report)
include h

theorem valid : Wire.Object.Valid report := by rw [h.data]; exact Wire.Object.valid _

theorem distinct (ma : PublicMember u keys a) (mb : PublicMember u keys b) (same : nameOf a = nameOf b) : a = b := by
  have names := h.fresh.1
  simp only [declarations,physical,List.map_map] at names
  exact distinct_keys names ((exposed_iff _).mpr ma) ((exposed_iff _).mpr mb) same

theorem lookup : report.getObjVal? n = .ok value ↔ Issued u keys modules n value := by
  rw [h.data,offeredFields,joined h.fresh]
  have src : (sources keys modules).reverse = offers (modules.flatMap (schemes (want keys))).reverse := by
    simp [sources,offers]
  rw [src,transform]
  simp only [declarations,physical,declaration,List.mem_map,exposed_iff,Prod.mk.injEq,
    Issued,Revealed,layout]
  simp

theorem row : (n,value) ∈ Wire.Object.rows report ↔ Issued u keys modules n value :=
  (Wire.Object.get h.valid).symm.trans h.lookup

theorem member (hit : PublicMember u keys m) :
    (nameOf m, Promises.offer m (layout u keys modules m)) ∈ Wire.Object.rows report :=
  h.row.mpr (.inl ⟨m,hit,rfl,rfl⟩)

theorem scheme (hit : Revealed keys modules n s) :
    (n,Promises.schemeOffer s) ∈ Wire.Object.rows report := h.row.mpr (.inr ⟨s,hit,rfl⟩)

theorem surface (r : Revealed keys modules n s) :
    ∃ key api m name, (key,api) ∈ Wire.Object.rows logical ∧ Interface.fromApi api = .ok m ∧
      m.schemes[name]? = some s ∧ n = m.name ++ "." ++ name ∧ Selected keys n := by
  obtain ⟨m,hit,name,get,qualified,asked⟩ := r.origin
  obtain ⟨key,api,seen,decoded⟩ := decoded_module h.loaded hit
  exact ⟨key,api,m,name,seen,decoded,get,qualified,asked⟩

theorem selected (row : (n,value) ∈ Wire.Object.rows report) : Selected keys n := by
  rcases h.row.mp row with ⟨_,hit,rfl,_⟩|⟨_,src,_⟩
  · exact hit.2.2
  · obtain ⟨_,_,_,_,_,ask⟩ := src.origin; exact ask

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
