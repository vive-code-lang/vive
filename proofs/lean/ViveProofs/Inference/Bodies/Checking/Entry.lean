-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Checking.Initial
import ViveProofs.Inference.Bodies.Checking.Infer

/-! At entry to the shared solver, every actual anchor is an
    ordinary type. The signature slots hold the authored
    labels, and all lexical call heads are selected. -/
namespace ViveProofs.Inference.Bodies.Checking
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (specification declarations)
variable {checker : BodyChecker} {work : Array Work} {env : TypeEnv} {ts : Headers.Templates}

structure Start (s : Headers.Schema) (work : Array Work) (q : Problem) : Prop where
  ready : Group.ReadyGroup (Allowed s) q
  shape : Shapes (Allowed s) q work.toList

theorem start (prep : prepare work env ext ts = .ok checker) (src : Plain (specification work env ts) work r)
    (load : privateInputs (declarations work) checker.problem = .ok () q) : Start (specification work env ts) work q := by
  let s := specification work env ts
  have ins := Setup.installation (Headers.prepared prep).catalog load
  have ord := ordinary prep src load
  have initial_ := Setup.ready prep ins src.1.distinct rfl ord
  have inc : Output.Includes s (Setup.Known q) := fun _ _ d => Setup.annotated prep ins d
  have use (n) (ok : Allowed s n) : Callable q n := Setup.callable prep ins rfl (ok.available inc)
  refine ⟨⟨⟨initial_,Setup.allocated prep ins,use⟩,Setup.settled prep ins⟩,?_⟩
  intro w mem
  have hit := Array.mem_toList.mp mem
  obtain ⟨f,found,layout⟩ := Headers.prepared_row prep src.1.distinct.unique hit
  obtain ⟨xs,body,shape⟩ := src.1.grammar hit
  exact ⟨⟨f,ins.signatures.symm ▸ found,Setup.labels layout⟩,xs,body,(Setup.environment prep ins).symm ▸ shape⟩

theorem start_profile (src : Plain (specification work env ts) work) (legal : Headers.LegalHeaders work env ext)
    (compatible : Declarations.Compatible (specification work env ts) work)
    (headers : ∀ w ∈ work, ∃ t, Persistence.ReadyWith env (Declarations.Proposal (specification work env ts) work) w t) :
    Declarations.Ready (specification work env ts) work := by
  obtain ⟨_,_,prep,load,ans⟩ := Declarations.discovery legal src.program compatible
  have req := ordinary prep src load
  rw [ans] at req
  exact ⟨src.1.distinct,req,headers,src.1.bodies Declarations.includes⟩

end ViveProofs.Inference.Bodies.Checking
