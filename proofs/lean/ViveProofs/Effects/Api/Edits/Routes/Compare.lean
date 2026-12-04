-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Graph
import ViveProofs.Effects.Api.Edits.Explicit
import ViveProofs.Effects.Api.Edits.Routes.Entry

/-! A declaration edit preserves the entire named API when
    it retains the value schemas and the headers on the finite
    forwarding path of the requested public procedure. -/
namespace ViveProofs.Effects.Api.Edits.Routes
open Vive.Surface
open Vive.Surface.Resolve

theorem required (load : ModuleGraph.restore c docs = .ok g) (ok : Frontend.admit g none opts = .ok front)
    (ordinary : front.operations = none) (pub : Exported g n) : ∃ sig, Walk g n sig ∧ Complete sig := by
  obtain ⟨_,receipt,run,_⟩ := (unprojected load ok ordinary).linked load ok ordinary
  obtain ⟨w,mem,_,public_,route⟩ := picked load run pub
  rw [←(linked_input ok ordinary receipt).1] at mem
  exact ⟨_,route,(complete_iff _).mpr (explicit load ok ordinary mem public_)⟩

theorem paired {p q : Program} (load : ModuleGraph.restore cap docs = .ok graph)
    (left : Frontend.admit graph none opts = .ok p.toFrontend) (source : p.operations = none)
    (load' : ModuleGraph.restore cap' docs' = .ok graph') (right : Frontend.admit graph' none opts' = .ok q.toFrontend)
    (source' : q.operations = none) (root : graph.root = graph'.root)
    (values : Link.Directory.catalogue graph = Link.Directory.catalogue graph') (pub : Exported graph n) (pub' : Exported graph' n)
    (before : Walk graph n sig) (after : Walk graph' n sig) :
    Preserved (Driver.interface p cfg) (Driver.interface q cfg) (some n) := by
  obtain ⟨_,sig_,typed⟩ := required load left source pub
  rw [sig_.unique load before] at typed
  obtain ⟨x,first,a,ids⟩ := (unprojected load left source).linked load left source
  obtain ⟨y,next,b,ids'⟩ := (unprojected load' right source').linked load' right source'
  apply input_query load left source load' right source' root first next
  exact ⟨(Link.Directory.linked ids a).trans (values.trans (Link.Directory.linked ids' b).symm),
    sig,exposed load a pub before typed,exposed load' b pub' after typed⟩

theorem preserved {p q : Program} (load : ModuleGraph.restore cap docs = .ok graph)
    (left : Frontend.admit graph none opts = .ok p.toFrontend) (source : p.operations = none)
    (load' : ModuleGraph.restore cap' docs' = .ok graph') (right : Frontend.admit graph' none opts' = .ok q.toFrontend)
    (source' : q.operations = none) (root : graph.root = graph'.root)
    (values : Link.Directory.catalogue graph = Link.Directory.catalogue graph') (pub : Exported graph n) (pub' : Exported graph' n)
    (kept : Retains graph graph' n) : Preserved (Driver.interface p cfg) (Driver.interface q cfg) (some n) := by
  obtain ⟨_,walk,_⟩ := required load left source pub
  exact paired load left source load' right source' root values pub pub' walk (walk.transport kept)

end ViveProofs.Effects.Api.Edits.Routes
