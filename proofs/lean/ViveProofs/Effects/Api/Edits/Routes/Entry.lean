-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Routes.Trace

/-! The form inferred for a selected public root, including a
    forwarding procedure, is uniquely determined by its
    original source path through the alias declarations. -/
namespace ViveProofs.Effects.Api.Edits.Routes
open Vive.Surface
open Vive.Surface.Resolve

def Exported (g : ModuleGraph) (n : String) := ∃ u d f, PublicFunction g u d f ∧ d.name.text = n

theorem picked (load : ModuleGraph.restore c docs = .ok g) (run : linkGraph g lib = .ok out) (pub : Exported g n) :
    ∃ w ∈ Elaboration.workList out.units, out.publicNames[n]? = some w.decl.name.text ∧ w.decl.isPublic ∧ Walk g n (form w.function) := by
  obtain ⟨u,d,f,src,rfl⟩ := pub
  obtain ⟨w,mem,hit,visible,key,origin⟩ := selected_work load run src
  have route := traced (Parser.Capture.restore_provenance load).namesUnique src.unit src.member src.value origin
  rw [key] at route
  exact ⟨w,mem,hit,visible,route⟩

theorem exposed (load : ModuleGraph.restore c docs = .ok g) (run : linkGraph g lib = .ok out)
    (pub : Exported g n) (headers : Walk g n spec) (typed : Complete spec) : Exposes out n spec := by
  obtain ⟨w,mem,hit,_,path⟩ := picked load run pub
  have form_ := Walk.unique load path headers
  rw [←form_,complete_iff] at typed
  exact ⟨w,mem,hit,typed,form_⟩

end ViveProofs.Effects.Api.Edits.Routes
