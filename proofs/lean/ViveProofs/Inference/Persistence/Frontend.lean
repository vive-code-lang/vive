-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Persistence.Authored
import ViveProofs.Effects.Link.Signatures

/-! From the restored source graph to the published signature
    table. Linking supplies distinct procedure names and keeps
    them outside the generated instance namespace. An authored
    procedure retains every type fixed by private discovery. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

open Headers
open ViveProofs.Effects (bodyView)

theorem Authored.transfer (h : Authored units env w f) (pair : bodyView g = bodyView f) : Authored units env w g := by
  have m : Authored units env w (bodyView f) := ⟨h.decl,h.path,h.body,h.params,h.keeps⟩
  rw [←pair] at m
  exact ⟨m.decl,m.path,m.body,m.params,m.keeps⟩

private theorem unique (h : Effects.Link.DistinctNames (Effects.Link.workNames ws)) : UniqueNames ws :=
  fun _ a _ b same => Effects.Link.unique_key _ _ h.unique (Array.mem_toList.mpr a) (Array.mem_toList.mpr b) same

private theorem original (h : Effects.Link.DistinctNames (Effects.Link.workNames ws)) (mem : w ∈ ws) :
    Original w.decl.name.text :=
  original_of_name (h.plain _ (List.mem_map.mpr ⟨w,Array.mem_toList.mpr mem,rfl⟩))

structure Published (units : Array (String × ParsedModule)) (env : TypeEnv) (out : CheckedModule) : Prop where
  rows : ∀ w ∈ workList units, ∃ f ∈ out.functions, Authored units env w f ∧
    out.types.signatures[w.decl.name.text]? = some (Effects.Link.contract f w.function f.effects)

/-- Every linked monomorphic declaration has a row at its original
    path and a matching contract in the final environment. Its types
    satisfy any source interpretation of the initial discovery pass. -/
theorem restored_authored (load : ModuleGraph.restore c docs = .ok graph)
    (ok : Frontend.admit graph provider opts = .ok front) (ordinary : front.operations = none) :
    ∃ env raw, checkPrepared front.linked.units env {} front.linked.publicDeclarations = .ok raw ∧
      Published front.linked.units env front.checked := by
  obtain ⟨_,_,expanded,linked,_,units,_⟩ := Effects.prepared_units ok ordinary
  have names := Effects.Link.linked_distinct (Effects.Link.expanded_identifiers load expanded) linked
  rw [←units] at names
  obtain ⟨env,raw,_,made,checked,_,eq⟩ := Effects.ordinary_frontend ok ordinary
  refine ⟨env,raw,made,⟨?_⟩⟩
  intro w mem
  obtain ⟨f,hit,claim⟩ := checkPrepared_authored made (unique names) mem (original names mem)
  obtain ⟨g,at_,view⟩ := ((Effects.admitted_bodies checked).trans eq.bodies).member hit
  have h := claim.transfer view
  have val : g.decl.value = .function w.function := by rw [h.decl]; exact ((Effects.Generation.work_iff ..).mp mem).function
  have published := Effects.Link.restored_signature load ok at_ val
  rw [h.decl] at published
  exact ⟨g,at_,h,published⟩

def publishedType (sig : FunctionType) : Ground := ⟨sig.params.toList,sig.result⟩

/-- When all parameters and the result are settled by annotations
    or eligible equations, the installed signature is exactly the
    one assigned by any ground typing of the resolved declarations. -/
theorem Published.exact (h : Published units env out) (mem : w ∈ workList units)
    (model : Guarded.Covered (Inference.Templates.schema units env) (inputs units))
    (all : Settled units env w) (types : Guarded.WellTyped (Inference.Templates.schema units env) (inputs units) ρ) :
    out.types.signatures[w.decl.name.text]?.map publishedType = some (ground ρ w.decl.name.text (source env w)) := by
  obtain ⟨_,_,claim,pub⟩ := h.rows w mem
  rw [pub]
  exact congrArg some (claim.exact model all types)

theorem Published.guarded (h : Published units env out) (mem : w ∈ workList units)
    (shape : Guarded.Recognized (Inference.Templates.schema units env) (inputs units) eqs)
    (inh : Guarded.Compatible (Inference.Templates.schema units env) (inputs units) eqs)
    (answer_ : Guarded.Answer (Inference.Templates.schema units env) (inputs units) eqs (w.decl.name.text,i) ty) :
    ∃ sig, out.types.signatures[w.decl.name.text]? = some sig ∧ (sig.params.toList.map Prod.snd ++ [sig.result])[i]? = some ty := by
  obtain ⟨_,_,claim,pub⟩ := h.rows w mem
  exact ⟨_,pub,claim.guarded shape inh _ _ (by rw [claim.decl]; exact answer_)⟩

end ViveProofs.Inference.Persistence
