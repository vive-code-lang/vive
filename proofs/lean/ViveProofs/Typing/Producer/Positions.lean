-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Attribution
import Vive.Core.Check.Flow.Products.Liveness
import ViveProofs.Typing.Producer.Assignment
import ViveProofs.Typing.Producer.Products

/-! The worklist that issued a procedure supplies the attribution
    premise for injection. It suffices to identify its stored transfer
    functions, entry and joins before proving the access rules. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing

theorem Issued.attribution (made : Issued q c table) :
    Preserved (env p q.decl plan) c.slots q.code facts (fun _ => Attributed (env p q.decl plan)) := by
  have matches_ (i : Nat) : c.slots[i]!.ty = (env p q.decl plan).ty i := by
    rw [made.ty]
    have scope := made.recorded.trace.configured
    obtain ⟨_,_,_,_,_,rfl⟩ := scope
    rfl
  constructor
  · exact Attributed.entry _
  · intro _ _ _ _ formed _ first_ _ merged
    exact Check.Flow.Product.attributed_join first_ formed.1 matches_ merged
  intro _ _ _ _ _ present _ k t step
  cases step <;> first | exact present | exact present.retire.result

theorem FormedBody.attributed (ok : FormedBody p q plan) (sent : Issued q c table) (links : Links p q c)
    (best : Vacancies.PrincipalFacts (env p q.decl plan) q.code facts) (hit : table pc = some row) :
    Attributed (env p q.decl plan) row.live :=
  ((ok.closedWith sent links best sent.attribution).1 _ _ hit).2

theorem Issued.stableMerge (made : Issued q c table)
    (valid : Frame → Prop)
    (join_ : ∀ {a b}, valid a → Fits (env p q.decl plan) a b → valid b) :
    StableMerge c.slots (fun _ => valid) := by
  intro _ _ _ _ left right first_ _ joint
  have le := (Check.joinLive_principal left right joint).1
  exact join_ first_ (made.aligned.typed_le left.1 le)

theorem FormedBody.activeOrigins (ok : FormedBody p q plan) (sent : Issued q c table) (links : Links p q c)
    (best : Vacancies.PrincipalFacts (env p q.decl plan) q.code facts)
    (sig : Signature (env p q.decl plan)) (nom : Nominals (env p q.decl plan)) (headers : Headers (env p q.decl plan))
    (operands_ : ∀ {pc : Nat} {op y n}, q.code[pc]? = some (.step op y n) → Shape (env p q.decl plan) op)
    (hit : table pc = some row) : ActiveOrigins (env p q.decl plan) row.live := by
  let g := env p q.decl plan
  have holds : Preserved g c.slots q.code facts (fun _ => ActiveOrigins g) := by
    refine ⟨ActiveOrigins.entry g,fun {pc} => sent.stableMerge (ActiveOrigins g) (fun old join_ => old.weaken join_) (pc := pc),?_⟩
    intro _ _ _ _ _ before fetch k t edge
    cases edge <;> first | exact before | exact before.retire.result sig nom headers (operands_ fetch)
  exact ((ok.closedWith sent links best holds).1 _ _ hit).2

end ViveProofs.Typing.Producer
