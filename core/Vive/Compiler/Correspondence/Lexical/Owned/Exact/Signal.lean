-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Preparation

/-!
# The physical observation is the next lexical action

The chosen placements recover the captured values on arrival and
at each backedge. A return or request after the final visit has the
same public operands as the source action after those visits.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

def Acceptable (sigs : Contracts) (sig : Signature) : Observation → Prop
  | .returned bit out => (sig.exit bit).accepts out
  | .request n args => (request sigs n).accepts args

def observe (sigs : Contracts) (sig : Signature) : Observation → Observation
  | .returned bit out => .returned bit (sig.projection.project out)
  | .request n args => .request n ((request sigs n).projection.project args)

private theorem identify {sigs : Contracts} {sig : Signature} {plan : Protocol}
    (ok : Allows ⟨whole,earlier ++ calls⟩ point (prepare sigs sig ps (ranges (responses sigs) earlier) plan) calls)
    (fits : Acceptable sigs sig point) :
    Seeks sigs sig loop (localTape ps whole (responses sigs) earlier) plan (calls.map (project (responses sigs)))
      (observe sigs sig point) := by
  induction plan generalizing loop ps whole earlier calls point with
  | unsupported | free => cases ok
  | again =>
    simp only [prepare] at ok
    split at ok <;> try contradiction
    split at ok <;> cases ok
  | enter xs k ih =>
    simp only [prepare] at ok
    split at ok <;> try contradiction
    rename_i visible_
    cases ok with
    | enter retained travel more =>
      have saved := captured visible_ retained
      apply Seeks.enter
      rw [saved]
      apply visits (hold := round xs k) travel
      exact ih _ (earlier := []) more fits
  | returns b bs =>
    simp only [prepare] at ok
    split at ok <;> try contradiction
    rename_i enough
    cases ok with
    | returns result =>
      simp only [observe,List.map_nil]
      have eq := Packet.actual _ enough result fits
      change _ = sig.projection.project _ at eq
      rw [←eq]
      exact .returns
  | test t next ih =>
    simp only [prepare] at ok
    split at ok <;> try contradiction
    rename_i can
    cases ok with
    | test pred more =>
      exact .test ((tested can).trans pred) (ih _ more fits)
  | call name bs next ih =>
    simp only [prepare] at ok
    split at ok <;> try contradiction
    rename_i enough
    cases ok with
    | request bound =>
      simp only [observe,List.map_nil]
      have eq := Packet.actual _ enough bound fits
      change _ = (request sigs name).projection.project _ at eq
      rw [←eq]
      exact .request
    | @call _ _ _ _ _ _ reply target _ more =>
      apply Seeks.call (reply := project (responses sigs) reply) target
      have sub := ih reply.ok (loop := loop) (earlier := earlier ++ [reply]) (by simpa [ranges,target] using more) fits
      simpa [received,localTape,project] using sub

theorem ask_selected {sigs : Contracts} {sig : Signature}
    (ok : Allows ⟨frame,calls⟩ point (completeRoles sigs sig [] plan) calls) (fits : Acceptable sigs sig point)
    (entered : (entire sig.width).project frame = args) :
    asks sigs sig args plan (calls.map (project (responses sigs))) (observe sigs sig point) := by
  have answer := identify (earlier := []) (loop := none) ok fits
  simpa [asks,localTape,snapshot_homes,entered] using answer

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
