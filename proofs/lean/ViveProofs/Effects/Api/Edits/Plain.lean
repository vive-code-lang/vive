-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Sources
import ViveProofs.Effects.Link.Order

/-! A plain source graph takes the direct linking path.
    The linked unit at each position retains the original
    declaration array. The public lookup selects the exact
    source spelling of every concrete root function. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface
open Driver (Interface)

open ViveProofs.Surface.Rewrite (Paired mapM_ok)
open Environment.Declarations (group groups)
open Inference.Persistence

def Unprojected (g : ModuleGraph) := ∀ u ∈ g.modules, u.parsed.declarations.any (fun d => d.value matches .projection ..) = false

structure Plain (g : ModuleGraph) : Prop where
  clear : Unprojected g
  single : g.modules.size ≤ 1
  privateTypes : ∀ u ∈ g.modules, ¬Symbols.exportsTypes u

theorem Plain.direct (h : Plain g) : (Resolve.Names.collect g).qualifiedTypes = false := by
  cases q : (Resolve.Names.collect g).qualifiedTypes
  · rfl
  rcases (Symbols.qualified g).mp q with large | ⟨u,mem,visible⟩
  · exact False.elim ((Nat.not_lt_of_ge h.single) large)
  exact False.elim (h.privateTypes u mem visible)

theorem Unprojected.identity (h : Unprojected g) (run : Expanded g p opts us) : us = g.modules := by
  have pairs := (mapM_ok ..).mp run
  apply Array.ext pairs.1.symm
  intro i a b
  have step := pairs.2 i b a
  have clear := h _ (Array.getElem_mem b)
  unfold Visibility.expand Operations.expandProjections at step
  dsimp only at step
  split at step
  · rename_i active
    cases clear.symm.trans active
  exact (Except.ok.inj step).symm

def Raw (u : UnitSource) (v : String × ParsedModule) := v.2.declarations = u.parsed.declarations

theorem Plain.originals (h : Plain g) (ok : Frontend.admit g provider opts = .ok front) (ord : front.operations = none) :
    Paired Raw g.modules front.linked.units := by
  obtain ⟨_,_,expand,run,_,units,_⟩ := prepared_units ok ord
  rw [h.clear.identity expand] at run
  change linkGraph g _ = .ok _ at run
  obtain ⟨_,pre,done_⟩ := Link.unqualified run h.direct
  rw [units,done_]
  apply pre.ordered.adapt
  intro x y _ pair
  apply Array.ext pair.declarations.1.symm
  intro i a b
  have renamed := pair.declarations.2 i b a
  unfold Symbols.rename at renamed
  simp only [h.direct,Bool.false_eq_true,↓reduceIte] at renamed
  exact (Except.ok.inj renamed).symm

def schemas (g : ModuleGraph) := g.modules.toList.map fun u => group (u.label,u.parsed)

theorem inputs (h : Paired Raw g.modules us) : schemas g = groups us := by
  unfold schemas groups
  rw [←Array.toList_map,←Array.toList_map]
  congr 1
  apply Array.ext (by simp [h.1])
  intro i a b
  simp only [Array.getElem_map,group]
  have eq := h.2 i (by simpa using a) (by simpa using b)
  unfold Raw at eq
  rw [eq]

def Authored (g : ModuleGraph) (n : String) (sig : Form) :=
  ∃ u d f, PublicFunction g u d f ∧ d.name.text = n ∧ Written.Explicit f ∧ form f = sig

theorem authored (load : ModuleGraph.restore c docs = .ok graph) (ok : Frontend.admit graph p opts = .ok front)
    (ord : front.operations = none) (raw : Paired Raw graph.modules front.linked.units) (found : Authored graph n spec) :
    Exposes front.linked n spec := by
  obtain ⟨u,d,f,source,rfl,explicit,rfl⟩ := found
  obtain ⟨src,mem,rows⟩ := raw.mem_left source.unit
  have seen : d ∈ src.2.declarations := by rw [rows]; exact source.member
  obtain ⟨_,_,pub,_⟩ := (Link.restored_graph_names load).effects ok ord source.unit source.member source.value source.concrete
  obtain ⟨key,hit⟩ := Link.restored_root load ok pub source.root source.visible
  rw [key] at hit
  let w : Elaboration.Work := ⟨src.1,d,f,src.2.statementHeads⟩
  exact ⟨w,(Generation.work_iff ..).mpr ⟨src,mem,d,seen,f,source.value,source.concrete,rfl⟩,hit,explicit,rfl⟩

end ViveProofs.Effects.Api.Edits
