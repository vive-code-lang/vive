-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Rigid.Admission

/-! Source domains and compatibility for a decoded
    numeric package definition. The rechecked header
    supplies the one binder and its authored declaration. -/
namespace ViveProofs.Inference.Bodies.Rigid
open Vive.Surface Vive.Surface.Elaboration Unification

open NumericRequirements (Legal)
open Inference.Templates (plan)
open Inference.Package (header_iff)
open Inference.Package.Intervals (archive_implies_iff)
open Vive.Surface.Package (Interface)

def Language (path : String) (src : ParsedModule) :=
  ∀ decl fn b, src.declarations = #[decl] → Inference.Package.Contract decl fn b → Profile path src (plan {} path decl fn b)

def Admitted (path : String) (src : ParsedModule) (d : NumericDomain) :=
  ∃ decl fn b, src.declarations = #[decl] ∧ Inference.Package.Contract decl fn b ∧ At path src decl fn b d

theorem scheme_domains (header : Inference.Package.Header src decl) (terms : Language path src)
    (check : checkScheme path src decl = .ok req) (legal : Legal d) :
    req.accepts d ↔ Admitted path src d := by
  obtain ⟨_,one,fn,b,h⟩ := header
  constructor
  · intro fit
    exact ⟨decl,fn,b,one,h,(domains h one (terms _ _ _ one h) check legal).mp fit⟩
  · rintro ⟨e,g,c,single,k,src_⟩
    have eq : decl = e := by simpa using congrArg Array.toList (one.symm.trans single)
    subst e
    exact (domains k one (terms _ _ _ one k) check legal).mpr src_

theorem archive_domains (load : Interface.fromApi api = .ok m) {key : String}
    (item : m.schemes[key]? = some payload) (terms : Language m.path payload.unit) (legal : Legal d) :
    payload.requirements.accepts d ↔ Admitted m.path payload.unit d := by
  obtain ⟨_,_,_,_,entry_⟩ := (Signatures.coherent load).schemes key payload item
  exact scheme_domains ((header_iff ..).mp entry_.header) terms entry_.checked legal

theorem archive_replacement (previous : Interface.fromApi api = .ok m) (next : Interface.fromApi api' = .ok n) {key : String}
    (first : m.schemes[key]? = some p) (second : n.schemes[key]? = some q)
    (oldBody : Language m.path p.unit) (newBody : Language n.path q.unit) :
    p.requirements.implies q.requirements ↔ ∀ d, Legal d → Admitted m.path p.unit d → Admitted n.path q.unit d := by
  rw [archive_implies_iff previous first]
  constructor
  · intro h d legal allowed
    exact (archive_domains next second newBody legal).mp (h d legal ((archive_domains previous first oldBody legal).mpr allowed))
  · intro h d legal allowed
    exact (archive_domains next second newBody legal).mpr (h d legal ((archive_domains previous first oldBody legal).mp allowed))

end ViveProofs.Inference.Bodies.Rigid
