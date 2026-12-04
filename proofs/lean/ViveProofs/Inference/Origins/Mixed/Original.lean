-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Mixed.Inventory

/-! Every visible binding edge after mixed frame adaptation comes from the original parsed declaration in the same input module. -/
namespace ViveProofs.Inference.Origins.Mixed

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Effects.Visibility (Expansion expand)
open ViveProofs.Effects.Link (Documents projection_labels labels restored_documents)
open ViveProofs.Surface.Rewrite (Paired mapM_ok)
open Vive.Core.Result (bind_ok)

private theorem projection (run : expand provider ops u = .ok v) :
    v.parsed.name = u.parsed.name ∧ labels v.parsed.declarations = inventory u.parsed.declarations.toList := by
  obtain ⟨m,kept,eq⟩ := bind_ok run
  cases Except.ok.inj eq
  exact ⟨(Effects.Visibility.expands_unit run).name,projection_labels kept⟩

theorem Namespace.expanded (source : Namespace g) (exp : Expansion g xs provider opts) : Labels {g with modules := xs} := by
  have pair := (mapM_ok ..).mp exp
  have key := owners pair (fun _ _ h => (projection h).1)
  have all (v : UnitSource) (mem : v ∈ xs) : Inference.Persistence.Plain v.parsed.name.text ∧
      Names (Effects.Link.labels v.parsed.declarations) := by
    obtain ⟨_,present,one⟩ := pair.mem_right mem
    obtain ⟨name,items⟩ := projection one
    rw [name,items]
    exact source.labels _ present
  exact ⟨key.symm ▸ source.distinct,fun _ mem => (all _ mem).1,fun _ mem => (all _ mem).2.distinct,
    fun _ mem => (all _ mem).2.spellings⟩

theorem unique (docs : Documents g) (comp : Companions g) (read : Frontend.admit (augmented g) provider opts = .ok front) :
    Headers.UniqueNames (workList front.linked.units) := by
  by_cases op : front.operations = none
  · obtain ⟨_,_,exp,link,_,units,_⟩ := Effects.prepared_units read op
    rw [units]
    exact ((augmented_names docs comp).expanded exp).work link
  · simp [Headers.UniqueNames,(Effects.operations_empty read op).1,workList]

theorem raw (vm : v ∈ (augmented g).modules) (decl : d ∈ v.parsed.declarations) :
    ∃ u ∈ g.modules, v.label = u.label ∧ (d ∈ u.parsed.declarations ∨ Synthesized g u d) := by
  obtain ⟨u,mem,name,_,_,eq,_,adds⟩ := (projected g).mem_right vm
  have seen := Array.mem_toList.mpr decl
  rw [eq] at seen
  exact ⟨u,mem,name,(List.mem_append.mp seen).imp Array.mem_toList.mp (adds d)⟩

theorem aliases (docs : Documents g) : Aliases (augmented g) := by
  intro v vm d decl
  obtain ⟨u,mem,_,here|other⟩ := raw vm decl
  · exact parsed_aliases docs u mem d here
  · exact other.2.1

theorem first (g : ModuleGraph) (mem : 0 < g.modules.size) : (augmented g).modules[0]!.label = g.modules[0]!.label := by
  have p := projected g
  have b : 0 < (augmented g).modules.size := p.1 ▸ mem
  rw [getElem!_pos _ 0 b,getElem!_pos _ 0 mem]
  exact (p.2 0 mem b).1

theorem source (loc : SourceAt (augmented g) path_ site k t) : SourceAt g path_ site k t := by
  obtain ⟨v,reg,where_,d,mem,at_,edge⟩ := loc
  obtain ⟨u,prop,eq,src|implicit_⟩ := raw reg mem
  · exact ⟨u,prop,eq.symm.trans where_,d,src,at_,edge⟩
  · exact (implicit_.1.no_edge edge).elim

theorem original (docs : Documents g) (comp : Companions g) (ok : Frontend.admit (augmented g) provider opts = .ok front)
    (member : f ∈ front.checked.functions) (read : Local f k t) : SourceAt g f.path f.decl.name.toSite k t :=
  source (linked_source ok (aliases docs) (unique docs comp ok) member read)

theorem restored_at (restore_ : ModuleGraph.restore config texts = .ok g)
    (ok : Frontend.admit (augmented g) provider opts = .ok front)
    (member : f ∈ front.checked.functions) (read : Local f k t) : SourceAt g f.path f.decl.name.toSite k t :=
  original (restored_documents restore_) (restored_companions restore_) ok member read

end ViveProofs.Inference.Origins.Mixed
