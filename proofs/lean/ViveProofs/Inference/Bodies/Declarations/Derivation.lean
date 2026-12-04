-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Declarations.Source

/-! For shared source bodies, a compatible lexical derivation
    supplies the private worklist's syntactic assumptions.
    Its equation models are exactly the families that can
    type every complete procedure body. -/
namespace ViveProofs.Inference.Bodies.Declarations
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema Family declarations assignment)

theorem erase (source : Placed s w) (p : Procedure s w ρ ds) (map : Resolves (Head s) hs (table s ρ)) :
    Headers.BodyWith s hs (assignment s.plans ρ) w.decl := by
  intro body sig code fn
  obtain ⟨_,form,locals,params,z,block⟩ := source.procedure.mp p
  rw [source.code form] at code
  rw [source.local_ ρ] at fn
  cases Option.some.inj code
  cases Option.some.inj fn
  obtain ⟨names_,calls⟩ := params.from_header
  rw [←names_]
  exact ⟨z.locals,(erase_block block rfl (source.shared _ form) (map.transfer calls)).2⟩

theorem restore (source : Placed s w) (base : Procedure s w ρ ds)
    (model : Headers.Body s (assignment s.plans family) w.decl) : ∃ ds, Procedure s w family ds := by
  obtain ⟨xs,form,locals,params,z,block⟩ := source.procedure.mp base
  obtain ⟨v,vp,same⟩ := params.rebind family
  obtain ⟨ns,typed⟩ := model xs _ (source.code form) (source.local_ family)
  rw [←vp.from_header.1] at typed
  have which := (resolves s family).transfer vp.from_header.2
  obtain ⟨out,ds',b,_⟩ := restore_block block rfl (source.shared _ form) same which typed
  exact ⟨ds',source.procedure.mpr ⟨xs,form,v,vp,out,b⟩⟩

def Compatible (s : Schema) (work : Array Work) := ∃ ρ, Joint s work ρ

theorem erases (program : Program s work) (assignment_ : Joint s work ρ) (map : Resolves (Head s) hs (table s ρ)) :
    ∀ d ∈ declarations work, Headers.BodyWith s hs (assignment s.plans ρ) d := by
  intro d mem
  obtain ⟨w,hit,rfl⟩ := Array.mem_map.mp mem
  obtain ⟨_,body⟩ := assignment_.2 w hit
  exact erase (program w hit) body map

theorem recognizes (program : Program s work) (ok : Compatible s work) : Headers.Recognized s (declarations work) := by
  obtain ⟨ρ,m⟩ := ok
  exact ⟨ρ,m.1,erases program m (resolves_clear s ρ)⟩

theorem erased (program : Program s work) (m : Joint s work ρ) : Headers.Models s (declarations work) ρ :=
  ⟨m.1,erases program m (resolves s ρ)⟩

theorem restored (program : Program s work) (base : Compatible s work) (m : Headers.Models s (declarations work) ρ) :
    Joint s work ρ := by
  refine ⟨m.1,?_⟩
  intro w mem
  obtain ⟨_,b⟩ := base
  obtain ⟨_,p⟩ := b.2 w mem
  exact restore (program w mem) p (m.2 _ (Array.mem_map.mpr ⟨w,mem,rfl⟩))

theorem models (program : Program s work) (base : Compatible s work) : Headers.Models s (declarations work) = Joint s work :=
  funext fun _ => propext ⟨restored program base,erased program⟩

end ViveProofs.Inference.Bodies.Declarations
