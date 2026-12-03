-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Attribution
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

end ViveProofs.Typing.Producer
