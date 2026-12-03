-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Workers.Prepared
import ViveProofs.Effects.Package.Emission.Query

/-! The final package output carries each required scheme in its
    selected logical module. Changing a declaration's source window
    changes the returned logical object. Reloading that object
    recovers the source and reaches the consumer's worker pipeline. -/

namespace ViveProofs.Inference.Package.Workers

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (Inputs Interface Prepared schemeRow)
open Effects.Package.Emission (Sent pick view)
open Effects.Package.Preparation (Run)
open Json (field?)
open Archive (Issued Present Rechecked)

/-- The logical object selects the last header for each origin,
    including every module when origins are unique. -/
theorem published (ok : Vive.Surface.Package.prepare i provider retain deps = .ok out)
    (chosen : pick i.modules m.origin = some m) : Sent out.logical m := by
  obtain ⟨t,h⟩ := Effects.Package.Preparation.stages ok
  refine ⟨i.scope,t.checked.env,?_⟩
  rw [h.logical,Effects.Package.Preparation.Stages.published,Effects.Package.Emission.field,chosen]
  rfl

private theorem viewed (h : Issued m path text src d gap payload) (s : Vive.Surface.Package.Scope) (e : TypeEnv) :
    Issued (view s e m) path text src d gap payload := ⟨h.toOrigin,h.stored⟩

theorem logical (send : Sent j m) (issue : Issued m path text src d gap payload) :
    ∃ api, field? j m.origin = some api ∧ Present api (schemeRow m.origin d.name.text (definition src gap)) := by
  obtain ⟨s,env,field⟩ := send
  exact ⟨_,field,(viewed issue s env).emitted⟩

theorem differs (x : Sent j m) (y : Sent j' n) (owner : m.origin = n.origin)
    (a : Issued m path text src d gap payload) (b : Issued n path' text' src' d' gap' payload')
    (mod : src.name.text = src'.name.text) (name : d.name.text = d'.name.text) (edit : gap ≠ gap') : j ≠ j' := by
  obtain ⟨s,e,old⟩ := x
  obtain ⟨s',e',new⟩ := y
  intro eq
  rw [eq,owner,new] at old
  exact (viewed a s e).differs (viewed b s' e') mod name edit (Option.some.inj old.symm)

/-- Two actual package preparations communicate through the emitted
    module object. The consumer parses the exact producer interval,
    links its definition, and allocates local physical procedures
    for the instance requests it generates. -/
theorem package_transfer {key : String}
    (build : Vive.Surface.Package.prepare srcInputs prov keep deps = .ok srcOut)
    (chosen : pick srcInputs.modules producer.origin = some producer)
    (issued : Issued producer path text src decl gap original) (field : field? srcOut.logical producer.origin = some api)
    (load : Interface.fromApi api = .ok m) (module_ : dstInputs.scope.modules[key]? = some m)
    (external : m.origin ∉ dstInputs.localModules)
    (accept : Vive.Surface.Package.prepare dstInputs prov' keep' deps' = .ok dstOut) :
    ∃ t d payload u p, Run dstInputs prov' keep' deps' t dstOut ∧
      Rechecked producer m decl.name.text (definition src gap) d payload ∧ Arrived dstInputs t dstOut m decl.name.text d payload u p := by
  obtain ⟨s,env,expected⟩ := published build chosen
  rw [Option.some.inj (field.symm.trans expected)] at load
  obtain ⟨t,d,payload,u,p,stages,reloaded,compiled⟩ := prepared_consumer (viewed issued s env) load module_ external accept
  exact ⟨t,d,payload,u,p,stages,⟨reloaded.name,reloaded.owner,reloaded.stored,reloaded.parsed,reloaded.valid⟩,compiled⟩

end ViveProofs.Inference.Package.Workers
