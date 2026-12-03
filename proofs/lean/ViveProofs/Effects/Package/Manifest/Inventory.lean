-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Documents

/-! Local manifest entries own their full registry origins.
    At all other origins the completed registry retains the
    last decoded external header exactly. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface.Package
open Std (HashMap)
open Lean (Json)

structure Inventory where
  identity : String
  specs : List ModuleSpec
  docs : List Json

def Inventory.owned (p : Inventory) := p.specs.map (p.identity ++ "/" ++ ·.name)

def Inventory.document? (p : Inventory) (out : Json) (origin : String) :=
  if origin ∈ p.owned then ViveProofs.Json.field? out origin else latest? p.docs origin

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Observation M} {t : Trace M}

namespace Captured

theorem owned (c : Captured o pkg ordinary specs docs t i) :
    (Inventory.mk pkg specs docs).owned = i.modules.toList.map Interface.origin := by
  have labels := congrArg (List.map (pkg ++ "/" ++ ·)) c.module_order.symm
  simp only [List.map_map,Function.comp_def] at labels
  rw [Inventory.owned,labels]
  apply List.map_congr_left
  intro m mem
  simp [Interface.origin,c.exported.2.2.2 m mem]

theorem own (c : Captured o pkg ordinary specs docs t i) (loc : m ∈ i.modules) :
    m.origin ∈ (Inventory.mk pkg specs docs).owned := by
  rw [c.owned]
  exact List.mem_map.mpr ⟨m,Array.mem_toList.mpr loc,rfl⟩

theorem local_ (c : Captured o pkg ordinary specs docs t i) (hit : Known i.scope m)
    (own : m.origin ∈ (Inventory.mk pkg specs docs).owned) : m ∈ i.modules := by
  rw [c.owned] at own
  obtain ⟨u,mem,eq⟩ := List.mem_map.mp own
  have known_ := c.exported.2.1.loaded _ (Array.mem_toList.mp mem)
  rw [Known,eq,hit] at known_
  exact Option.some.inj known_ ▸ Array.mem_toList.mp mem

private theorem outside (ms : List Interface) (sep : ∀ m ∈ ms, m.origin ≠ k) (s : Scope) :
    (ms.foldl (fun t m => t.add m true) s).modules[k]? = s.modules[k]? := by
  induction ms generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun _ mem => sep _ (.tail _ mem))]
    change (s.modules.insert x.origin x)[k]? = s.modules[k]?
    simp [HashMap.getElem?_insert,sep _ (.head _)]

theorem declared (c : Captured o pkg ordinary specs docs t i) (miss : k ∉ (Inventory.mk pkg specs docs).owned) :
    i.scope.modules[k]? = t.deps.modules[k]? := by
  have away (src : Interface) (mem : src ∈ t.registry.modules) : src.origin ≠ k := by
    obtain ⟨u,seen,closed⟩ := c.batch.modules.mem_left mem
    exact fun eq => miss ((closed.origin.trans eq) ▸ c.own seen)
  rw [c.batch.external away,Trace.scope,Vive.Surface.Package.Manifest.Registry.scope,←Array.foldl_toList]
  exact outside _ (fun x hx => away _ (Array.mem_toList.mp hx)) _

theorem external_iff (c : Captured o pkg ordinary specs docs t i) (miss : k ∉ (Inventory.mk pkg specs docs).owned) :
    i.scope.modules[k]? = some m ↔ ∃ doc, latest? docs k = some doc ∧ Interface.fromApi doc = .ok m := by
  rw [c.declared miss,registered_docs c.deps]

theorem available (c : Captured o pkg ordinary specs docs t i) (miss : k ∉ (Inventory.mk pkg specs docs).owned)
    (doc_ : latest? docs k = some doc) : ∃ recv, Interface.fromApi doc = .ok recv ∧ i.scope.modules[k]? = some recv := by
  obtain ⟨m,read,_⟩ := decode c.deps doc_
  exact ⟨m,read,(c.external_iff miss).mpr ⟨doc,doc_,read⟩⟩

end Captured
end ViveProofs.Effects.Package.Manifest
