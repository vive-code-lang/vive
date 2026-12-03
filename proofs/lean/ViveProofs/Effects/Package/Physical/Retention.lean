-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Physical.Selection

/-! Every key written by the physical pass corresponds to an actual
    local forwarding declaration. Files with no affected keys survive
    at the same array index, including required numeric definitions. -/
namespace ViveProofs.Effects.Package.Physical
open Vive.Surface
open Vive.Surface.Package
open Forwarding
open Resolve (forwardedDecl)
open Std (HashMap)

theorem requested (load : Forwarding.declarations units s = .ok table) (alias_ : Forward.Alias table key_) :
    key_ ∈ names units := by
  obtain ⟨fn,t,bs,found,route⟩ := alias_
  rcases original load found with ⟨a,sel,form⟩|⟨_,_,_,_,stop,_⟩
  · obtain ⟨mem,eq⟩ := local_source sel
    have call : (key_,t.text) ∈ requests units := requests_iff.mpr ⟨a,mem,eq,fn,t,bs,form,route,rfl⟩
    exact Array.mem_map.mpr ⟨_,call,rfl⟩
  · cases stop.symm.trans route

theorem Batch.memoized_iff (h : Batch s contracts units ds st out) : k ∈ st.resolved ↔ Forward.Alias ds k := by
  constructor
  · exact Forward.stored_alias h.collected
  · intro link
    obtain ⟨f,_,slot⟩ := h.memo.2 k (requested h.declarations link)
    simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,slot link]

theorem Batch.retained (h : Batch s contracts units ds st out) (none_ : d.name.text ∉ names units) :
    forwardedDecl st d = d := by
  have empty : d.name.text ∉ st.resolved :=
    fun hit => none_ (requested h.declarations (h.memoized_iff.mp hit))
  simp [forwardedDecl,HashMap.getElem?_eq_none empty]

theorem retained (read : resolveForwards units s contracts = .ok out) (src : Present units p d) (none_ : d.name.text ∉ names units) :
    Present out p d := by
  by_cases quiet : requests units = #[]
  · rw [empty quiet] at read; cases read; exact src
  obtain ⟨_,_,batch⟩ := (nonempty_iff quiet).mp read
  have present := batch.installs src
  rwa [batch.retained none_] at present

def Quiet (units : Units) (u : ParsedModule) := ∀ d ∈ u.declarations, d.name.text ∉ names units

theorem Batch.quiet (h : Batch s contracts units ds st out) (none_ : Quiet units u) : install st (p,u) = (p,u) := by
  have same : u.declarations.map (forwardedDecl st) = u.declarations.map id :=
    Array.map_congr_left fun d mem => h.retained (none_ d mem)
  simp [install,same]

theorem unit_at {i : Nat} (ok : resolveForwards units scope contracts = .ok out) (at_ : units[i]? = some (p,u)) (quiet : Quiet units u) :
    out[i]? = some (p,u) := by
  by_cases none_ : requests units = #[]
  · rw [empty none_] at ok; cases ok; exact at_
  obtain ⟨_,_,batch⟩ := (nonempty_iff none_).mp ok
  simp [batch.installed,at_,batch.quiet quiet]

theorem unit_mem (ok : resolveForwards units scope contracts = .ok out) (mem : (p,u) ∈ units) (quiet : Quiet units u) :
    (p,u) ∈ out := by
  obtain ⟨_,at_⟩ := Array.mem_iff_getElem?.mp mem
  exact Array.mem_of_getElem? (unit_at ok at_ quiet)

theorem singleton (ok : resolveForwards units scope contracts = .ok out) (mem : (p,u) ∈ units)
    (one : u.declarations = #[d]) (off : d.name.text ∉ names units) : (p,u) ∈ out :=
  unit_mem ok mem (by simpa [Quiet,one] using off)

theorem cycle (load : Forwarding.declarations units s = .ok ds) (asked : k ∈ names units) (loop : Forward.Below ds k k) :
    ∃ msg, resolveForwards units s contracts = .error msg := by
  cases eq : resolveForwards units s contracts with
  | error e => exact ⟨_,rfl⟩
  | ok out =>
    rcases possible_iff.mp ⟨out,eq⟩ with miss | ⟨table,read,_,all_⟩
    · simp [names,miss] at asked
    cases Except.ok.inj (load.symm.trans read)
    obtain ⟨_,derivation⟩ := all_ k asked
    obtain ⟨_,hit⟩ := Forward.resolve_iff.mpr derivation
    obtain ⟨_,failed⟩ := Forward.cycle loop
    cases hit.symm.trans failed

end ViveProofs.Effects.Package.Physical
