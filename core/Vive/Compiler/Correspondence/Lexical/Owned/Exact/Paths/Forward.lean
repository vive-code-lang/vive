-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths.Reply

/-!
# Following one lexical action in the selected worker

Locate the same request, then install its actual response or enter
the pending helper. The raw reply projects to the original public
one and the resumed states agree.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
open Core Reference Marked

variable {g : Checked} {ctx : Session g σ} {p : Program}

def Realizes (p : Program) (ctx : Session g σ) (a : Location σ) (event : Event σ) (b : Focus σ) :=
  ∃ next, Step p ctx a event next ∧ next.expose p = b

theorem forward (family : Family p g) (live : Active p ctx a) (step : Move p (p.environment ctx) (a.expose p) event b) :
    Realizes p ctx a event b := by
  have locate {point} := (live.next_iff family (point := point)).mp
  cases step with
  | enter request inside =>
    obtain ⟨j,t,path,site⟩ := locate request
    cases site with
    | call fetch prep found =>
      obtain ⟨member⟩ := family.local_ found inside
      exact ⟨_,⟨j,t,_,path,.enter fetch prep found member.internal,inside,rfl⟩,rfl⟩
  | call request body =>
    obtain ⟨j,t,path,site⟩ := locate request
    cases site with
    | call fetch prep found =>
      obtain ⟨_,_,reply,eq,same⟩ := supplied family (live.advance path).running fetch prep found body
      refine ⟨_,⟨j,t,_,path,.reply fetch prep reply,rfl,?_⟩,?_⟩
      · simp [eq,same]
      · simp [eq]
  | release request =>
    obtain ⟨j,t,path,site⟩ := locate request
    cases site with
    | release fetch ran _ _ event effect =>
      refine ⟨_,⟨j,t,_,path,.op fetch ran event,rfl,?_⟩,?_⟩
      · simp [effect]
      · simp [effect]
  | item request replaced =>
    obtain ⟨j,t,path,site⟩ := locate request
    cases site with
    | item fetch diff =>
      obtain ⟨effect,ran,value,mem⟩ := Exchange.run_of_replace (policy := ctx.policy) (m := a.mem) diff replaced
      refine ⟨_,⟨j,t,_,path,.op fetch ran rfl,rfl,?_⟩,?_⟩
      · simp [←value,mem]
      · simp [←value,mem]
  | text request eq =>
    obtain ⟨j,t,path,site⟩ := locate request
    cases site with
    | text fetch =>
      have step := Marked.compareTextRun (policy := ctx.policy) eq
      refine ⟨_,⟨j,t,_,path,.op fetch step rfl,rfl,?_⟩,?_⟩
      · simp
      · simp

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
