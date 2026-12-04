-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Inspected
import ViveProofs.Effects.Environment.Tables
import ViveProofs.Inference.Headers.Decide

/-! In a provider-free ordinary source an omitted result
    cannot inherit a type from another declaration of its
    symbol. Successful admission thus makes the header of
    each public ground procedure fully explicit. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface
open Driver (Interface)

open Inference Inference.Persistence
open Elaboration (Work workList)
open Vive.Core.Result (bind_ok)

theorem unlisted (keys : Link.DistinctNames (Link.workNames (workList us))) (mem : w ∈ workList us)
    (missing : w.function.result = none) : Environment.Vacant us w.decl.name.text := by
  intro u unit d row f has mono present same
  let target : Work := ⟨u.1,d,f,u.2.statementHeads⟩
  have known : target ∈ workList us :=
    (Generation.work_iff ..).mpr ⟨u,unit,d,row,f,has,by simp [mono],rfl⟩
  have eq := Link.unique_key (fun z : Work => z.decl.name.text) _ keys.unique (Array.mem_toList.mpr known) (Array.mem_toList.mpr mem) same
  apply present
  change target.function.result = none
  rw [eq,missing]

theorem required (legal : Headers.Legal env ext w) (pub : w.decl.isPublic)
    (alone : w.function.result = none → env.signatures[w.decl.name.text]? = none) : Written.Explicit w.function := by
  constructor
  · intro p h
    cases slot : p.type
    · have law := legal.2.1 p h
      simp [Headers.ParameterOK,slot,Headers.Omission,pub] at law
    · rfl
  · cases tag : w.function.result
    · have law := legal.2.2
      simp [Headers.ResultOK,tag,alone tag,Headers.InferredResult,pub] at law
    · rfl

theorem headers (pass : Elaboration.checkPrepared us env ext pub = .ok raw) : Headers.LegalHeaders (workList us) env ext := by
  unfold Elaboration.checkPrepared at pass
  obtain ⟨_,_,pass⟩ := bind_ok pass
  obtain ⟨_,prep,_⟩ := bind_ok pass
  exact (Headers.prepare_iff ..).mp ⟨_,prep⟩

theorem explicit (load : ModuleGraph.restore c docs = .ok g) (ok : Frontend.admit g none opts = .ok front)
    (ordinary : front.operations = none) (member : w ∈ workList front.linked.units) (pub : w.decl.isPublic) :
    Written.Explicit w.function := by
  obtain ⟨_,_,run⟩ := (invocation ok ordinary).run
  obtain ⟨_,_,_,start,reads⟩ := pipeline_phases run
  apply required ((headers reads.prepared).2 _ member) pub
  intro none_
  have init := Environment.Declarations.entering_source start
  rw [Environment.vacant init (unlisted (work_names load ok ordinary) member none_)]
  simp

end ViveProofs.Effects.Api.Edits
