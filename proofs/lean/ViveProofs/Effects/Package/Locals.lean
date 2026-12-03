-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Registry

/-! Every authored local module is found by its exact name, even
    when a synthetic package qualifier has the same spelling. -/
namespace ViveProofs.Effects.Package
open Vive.Surface.Package
open Std (HashMap)

theorem origin_name {m u : Interface} (same_ : m.package = u.package) (key_ : m.origin = u.origin) : m.name = u.name := by
  have h := congrArg String.toList key_
  simp [Interface.origin,same_] at h
  exact congrArg String.mk h

private theorem retained (base : Locates s m.name m) (pkg : u.package = m.package) :
    (s.qualify u true).getD m.name [] = [m.origin] := by
  unfold Scope.qualify
  dsimp only
  by_cases clash : u.qualifiedName = m.name
  · have known : s.modules.contains (u.package ++ "/" ++ u.qualifiedName) := by
      rw [pkg,clash,←Interface.origin,HashMap.contains_eq_isSome_getElem?,base.2]
      rfl
    simp [known,base.1]
  · split
    · exact base.1
    · simpa [HashMap.getD_insert,clash] using base.1

theorem Locates.add (s : Scope) (m : Interface) : Locates (s.add m true) m.name m := by
  refine ⟨?_,known_add ..⟩
  change ((s.qualify m true).insert m.name [m.origin]).getD m.name [] = _
  simp

theorem Locates.keep (hit : Locates s m.name m) (pkg : u.package = m.package) (off : u.name ≠ m.name) :
    Locates (s.add u true) m.name m := by
  refine ⟨?_,hit.2.retain (fun eq => off (origin_name pkg eq))⟩
  change ((s.qualify u true).insert u.name [u.origin]).getD m.name [] = _
  simp [HashMap.getD_insert,off,retained hit pkg]

def Addresses (identity : String) (ms : List Interface) :=
  (ms.map Interface.name).Nodup ∧ ∀ m ∈ ms, m.package = identity

theorem Addresses.origins (valid : Addresses pkg ms) : (ms.map Interface.origin).Nodup := by
  induction ms with
  | nil => simp
  | cons head ms ih =>
    obtain ⟨apart,uniq⟩ := List.nodup_cons.mp valid.1
    refine List.nodup_cons.mpr ⟨?_,ih ⟨uniq,fun _ h => valid.2 _ (.tail _ h)⟩⟩
    intro hit
    obtain ⟨m,mem,eq⟩ := List.mem_map.mp hit
    have same_ := (valid.2 m (.tail _ mem)).trans (valid.2 head (.head _)).symm
    exact apart (List.mem_map.mpr ⟨m,mem,origin_name same_ eq⟩)

private theorem keeping (xs : List Interface) (other : ∀ u ∈ xs, u.package = m.package ∧ u.name ≠ m.name)
    (known : Locates s m.name m) : Locates (xs.foldl (fun scope u => scope.add u true) s) m.name m := by
  induction xs generalizing s with
  | nil => exact known
  | cons x xs ih => exact ih (fun _ h => other _ (.tail _ h)) (known.keep (other x (.head _)).1 (other x (.head _)).2)

theorem Addresses.localName (valid : Addresses pkg ms) (mem : m ∈ ms) :
    Locates (ms.foldl (fun scope u => scope.add u true) s) m.name m := by
  induction ms generalizing s with
  | nil => cases mem
  | cons head ms ih =>
    obtain ⟨apart,uniq⟩ := List.nodup_cons.mp valid.1
    rcases List.mem_cons.mp mem with eq|member
    · subst m
      refine keeping ms ?_ (.add s head)
      intro m seen
      exact ⟨(valid.2 m (.tail _ seen)).trans (valid.2 head (.head _)).symm,
        fun eq => apart (List.mem_map.mpr ⟨m,seen,eq⟩)⟩
    · exact ih ⟨uniq,fun _ h => valid.2 _ (.tail _ h)⟩ member

theorem local_module {ms : Array Interface} (coherent : Coherent s) (addresses : Addresses pkg ms.toList) (member : m ∈ ms) :
    (ms.foldl (fun scope u => scope.add u true) s).module? m.name = .ok m := by
  rw [←Array.foldl_toList,module_iff (coherent.group ..)]
  exact addresses.localName (Array.mem_toList.mpr member)

def Named (s : Scope) (mods : Array Interface) := ∀ m ∈ mods, Locates s m.name m

theorem Named.loaded (names : Named s mods) : Loaded s mods := fun m mem => (names m mem).2

theorem Named.resolve (names : Named s mods) (ok : Coherent s) (mem : m ∈ mods) : s.module? m.name = .ok m :=
  (module_iff ok).mpr (names _ mem)

theorem initial_names (mods : Array Interface) (h : Addresses p mods.toList) :
    Named (mods.foldl (fun scope u => scope.add u true) base) mods := by
  rw [←Array.foldl_toList]
  exact fun m mem => h.localName (Array.mem_toList.mpr mem)

variable {scope : Scope}

theorem Batch.labels (b : Batch s inputs scope mods) : mods.map Interface.name = inputs.map Interface.name := by
  symm
  apply b.modules.mapM_eq (m := Id) (f := Interface.name) (g := Interface.name)
  intro i r pair
  exact (congrArg Interface.name pair.header).symm

theorem Batch.addresses (b : Batch s inputs scope mods) (before : Addresses p inputs.toList) : Addresses p mods.toList := by
  constructor
  · rw [←Array.toList_map,b.labels,Array.toList_map]
    exact before.1
  intro r mem
  obtain ⟨m,hit,pair⟩ := b.modules.mem_right (Array.mem_toList.mp mem)
  rw [pair.header]
  exact before.2 m (Array.mem_toList.mpr hit)

private theorem registered (xs : List Interface) (s t : Scope) (eq : s.modules = t.modules) :
    (xs.foldl enroll s).modules = (xs.foldl (fun scope u => scope.add u true) t).modules := by
  induction xs generalizing s t with
  | nil => exact eq
  | cons m ms ih =>
    apply ih
    change s.modules.insert m.origin m = t.modules.insert m.origin m
    rw [eq]

theorem Batch.loaded (b : Batch s inputs scope mods) (before : Addresses p inputs.toList) : Loaded scope mods := by
  intro r mem
  unfold Known
  rw [b.registry,registered mods.toList s s rfl]
  exact known_group _ (b.addresses before).origins (Array.mem_toList.mpr mem)

theorem Batch.names (b : Batch s inputs scope mods) (h : Coherent s) (before : Addresses p inputs.toList) (local_ : Named s inputs) :
    Named scope mods := by
  intro m mem
  refine ⟨?_,b.loaded before m mem⟩
  obtain ⟨owner,src,closed⟩ := b.modules.mem_right mem
  have same : m.name = owner.name := by rw [closed.header]
  rw [(b.scope h).1,same,closed.origin]
  exact (local_ _ src).1

/-- Local ownership survives both alias registration and the
    subsequent materialization of public forwarding contracts. -/
theorem local_closure (dep : Coherent s) (addresses : Addresses p inputs.toList)
    (ok : closeExports (inputs.foldl (fun scope u => scope.add u true) s) inputs = .ok (scope,mods)) :
    Coherent scope ∧ Named scope mods ∧ Addresses p mods.toList := by
  obtain ⟨coherent,loaded⟩ := prepared_scope s inputs dep addresses.origins true
  have batch := close_exports coherent loaded ok
  exact ⟨(batch.scope coherent).2,batch.names coherent addresses (initial_names inputs addresses),batch.addresses addresses⟩

end ViveProofs.Effects.Package
