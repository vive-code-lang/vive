-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths.Reply

/-!
# Reading the next physical response in the lexical invocation

Each completed visible action matches the source query and
its transition. The reached physical frame gives the input
occupancy for an invocation and the selected public role values.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
open Core Reference Marked

variable {g : Checked} {ctx : Session g σ} {p : Program}

theorem Action.source (family : Family p g) (step : Action ctx a event b) (live : Active p ctx a) (visible : event.visible p) :
    Move p (p.environment ctx) (a.expose p) (event.expose p) (b.expose p) := by
  obtain ⟨member⟩ := live.checked
  have past := live.running
  cases step with
  | enter fetch prep found _ => exact .enter (member.invoked family.aligned past fetch prep found) visible
  | reply fetch prep response =>
    obtain ⟨_,found⟩ := Response.find response
    simp only [Event.expose_call,Location.expose_reply,project_answer]
    exact .call (member.invoked family.aligned past fetch prep found) (received family past fetch prep response)
  | op fetch ran event =>
    simp only [Event.expose_plain,Location.expose_reply]
    cases member.instruction fetch with
    | call _ => contradiction
    | item diff =>
      obtain ⟨replace_,mem⟩ := Exchange.replace_of_run diff ran
      cases (List.cons.inj event).1
      simp only [project_item,mem]
      exact .item (member.replaced family.aligned past fetch) replace_
    | text =>
      obtain ⟨decision,_,mem⟩ := comparedText ran
      cases (List.cons.inj event).1
      simp only [project_text,mem]
      exact .text (member.compared family.aligned past fetch) decision
    | primitive ok =>
      cases changed (primitive ok) past.reached.inert ran with
      | release mark held releases mem =>
        cases (List.cons.inj (event.symm.trans releases)).1
        simp only [project_release,mem]
        exact .release (member.dropped family.aligned past fetch mark held)
      | silent _ none_ _ => rw [none_] at event; contradiction
      | text => simp [ordinary,isText] at ok

theorem backward (family : Family p g) (live : Active p ctx a) (step : Step p ctx a event b) :
    Move p (p.environment ctx) (a.expose p) event (b.expose p) := by
  obtain ⟨_,_,_,path,action,visible,rfl⟩ := step
  simpa using action.source family (live.advance path) visible

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
