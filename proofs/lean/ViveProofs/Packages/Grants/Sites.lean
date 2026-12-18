-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Grants.Reproducibility

/-! An ABI's ordered grant vector depends on the provider, slot types
    and named callees of each checked worker, and on the nominal record
    declarations. Their discovery order is immaterial. -/
namespace ViveProofs.Packages.Grants
open Vive.Core Vive.Compiler.Package

structure Site where
  name : String
  calls : List String
  origin : String
  leaf : Option NativeLeaf
  slots : List Ty

def view (q : CheckedProc) : Site := ⟨q.decl.name,calls q,q.decl.origin,q.decl.nativeLeaf,Storage.slots q⟩

structure Layouts (xs ys : List Record) : Prop where
  members : ∀ r, r ∈ xs ↔ r ∈ ys
  lookup : ∀ (n : String), (Record.byName xs)[n]? = (Record.byName ys)[n]?

private theorem by_name {xs : List Record} (distinct : (xs.map Record.name).Nodup) :
    (Record.byName xs)[n]? = some v ↔ v ∈ xs ∧ v.name = n := by
  have unique : ((xs.map fun r => (r.name,r)).map Prod.fst).Nodup := by simpa [List.map_map,Function.comp_def] using distinct
  rw [Record.byName,table_iff unique]
  simp [List.mem_map]

theorem Layouts.perm (same : xs.Perm ys) (unique : (xs.map Record.name).Nodup) : Layouts xs ys := by
  refine ⟨fun _ => same.mem_iff,fun n => ?_⟩
  have other := (same.map Record.name).nodup_iff.mp unique
  have hit (r) : (Record.byName xs)[n]? = some r ↔ (Record.byName ys)[n]? = some r := by
    rw [by_name unique,by_name other,same.mem_iff]
  cases x : (Record.byName xs)[n]? <;> cases y : (Record.byName ys)[n]? <;> simp_all

theorem Layouts.symm (l : Layouts xs ys) : Layouts ys xs := ⟨fun r => (l.members r).symm,fun n => (l.lookup n).symm⟩

theorem Layouts.owns (l : Layouts xs ys) : Storage.Owns xs slots r a ↔ Storage.Owns ys slots r a := by
  have same : Storage.children xs = Storage.children ys := by
    funext t
    cases t <;> simp only [Storage.children,l.lookup]
  unfold Storage.Owns Storage.Stored
  rw [same,l.members]

def Distinct (p : Checked) := (p.procs.map (·.decl.name)).Nodup

structure Equivalent (p q : Checked) : Prop where
  left : Distinct p
  right : Distinct q
  layouts : Layouts p.records q.records
  sites : ∀ v, v ∈ p.procs.map view ↔ v ∈ q.procs.map view

theorem Equivalent.perm {p q : Checked} (known : Distinct p) (names : (p.records.map Record.name).Nodup)
    (types : p.records.Perm q.records) (workers : (p.procs.map view).Perm (q.procs.map view)) : Equivalent p q := by
  have keys : (p.procs.map (·.decl.name)).Perm (q.procs.map (·.decl.name)) := by
    simpa [List.map_map,Function.comp_def,view] using workers.map Site.name
  exact ⟨known,keys.nodup_iff.mp known,Layouts.perm types names,fun _ => workers.mem_iff⟩

theorem Equivalent.symm (h : Equivalent p q) : Equivalent q p :=
  ⟨h.right,h.left,h.layouts.symm,fun v => (h.sites v).symm⟩

private theorem direct (layouts : Layouts p.records q.records) (same : view x = view y) :
    Direct p x k ↔ Direct q y k := by
  obtain ⟨_,_,owner,provider,slots⟩ := Site.mk.inj same
  simp only [Direct,Provider,owner,provider,slots,layouts.owns]

private theorem lookup (h : Equivalent p q) (m : x ∈ p.procs) : ∃ y ∈ q.procs, view y = view x :=
  List.mem_map.mp ((h.sites _).mp (List.mem_map.mpr ⟨x,m,rfl⟩))

private theorem pick (d : Distinct p) : (sources p).Offers p.procs k n ↔
    ∃ x ∈ p.procs, x.decl.name = n ∧ Direct p x k := by
  apply Symbols.offers_iff
  intro x mx y my eq
  have same : x=y := ProcedureScope.distinct_images d mx my eq
  rw [same]; exact id

private theorem seeds (h : Equivalent p q) (use_ : (sources p).Offers p.procs k n) :
    (sources q).Offers q.procs k n := by
  obtain ⟨x,m,rfl,offer⟩ := (pick h.left).mp use_
  obtain ⟨y,mem,same⟩ := lookup h m
  exact (pick h.right).mpr ⟨y,mem,(Site.mk.inj same).1,(direct h.layouts same.symm).mp offer⟩

private theorem edge (h : Equivalent p q) (use_ : (sources p).From p.procs n k) :
    (sources q).From q.procs n k := by
  obtain ⟨x,m,rfl,call⟩ := use_
  obtain ⟨y,mem,same⟩ := lookup h m
  obtain ⟨name,ordinary,_,_,slots⟩ := Site.mk.inj same
  refine ⟨y,mem,name,?_⟩
  rcases call with explicit | ⟨r,a,owned,target⟩
  · left
    apply (Environment.calls_iff y k).mp
    rw [ordinary]
    exact (Environment.calls_iff x k).mpr explicit
  · right
    rw [Cleanup,slots]
    exact ⟨r,a,h.layouts.owns.mp owned,target⟩

theorem Equivalent.requires (h : Equivalent p q) : Requires p n k ↔ Requires q n k :=
  Dependencies.Inherits.congr (fun _ _ => ⟨edge h,edge h.symm⟩) (fun _ => ⟨seeds h,seeds h.symm⟩)

theorem publication (h : Equivalent (callbackGraph p) (callbackGraph q))
    (left : Publication.ABI src p n m a) (right : Publication.ABI other q n s b) :
    a.grants = b.grants := (left.equal_grants right).mpr (fun _ => h.requires)

end ViveProofs.Packages.Grants
