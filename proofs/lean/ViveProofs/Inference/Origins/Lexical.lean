-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Registration
import ViveProofs.Effects.Link.Slots

/-! Each emitted lexical binding in the frontend of a parsed module graph has a source path beginning at that worker’s own declared parameters. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Effects.Link (Documents DistinctNames workNames linked_distinct unique_key restored_documents)

theorem distinct_work (ok : DistinctNames (workNames ws)) : Headers.UniqueNames ws :=
  fun _ a _ b key => unique_key _ _ ok.unique (Array.mem_toList.mpr a) (Array.mem_toList.mpr b) key

theorem frontend_unique (docs : Documents graph) (run : Frontend.admit graph provider opts = .ok front) :
    Headers.UniqueNames (workList front.linked.units) := by
  by_cases op : front.operations = none
  · obtain ⟨_,_,exp,link,_,units,_⟩ := Effects.prepared_units run op
    rw [units]
    exact distinct_work (linked_distinct (docs.expanded exp) link)
  · simp [Headers.UniqueNames,(Effects.operations_empty run op).1,workList]

theorem frontend_lexical (docs : Documents graph) (run : Frontend.admit graph provider opts = .ok front)
    (member : f ∈ front.checked.functions) : Lexical f :=
  (frontend_worker run member).lexical (frontend_unique docs run)

theorem Lexical.edge (h : Lexical f) (shape : f.decl.value = .function fn) (hit : f.origins[k]? = some t) :
    Source (written fn) fn k t := by
  obtain ⟨_,decl,edges⟩ := h
  cases DeclValue.function.inj (shape.symm.trans decl)
  exact edges k t hit

/-- The actual resolved declaration starts with its own authored parameter
    tokens. Its lexical scope at each nested use selects that site's binder. -/
theorem restored_origin (load : ModuleGraph.restore config files = .ok graph)
    (run : Frontend.admit graph provider opts = .ok front) (member : f ∈ front.checked.functions)
    (shape : f.decl.value = .function fn) (hit : f.origins[k]? = some t) : Source (written fn) fn k t :=
  (frontend_lexical (restored_documents load) run member).edge shape hit

end ViveProofs.Inference.Origins
