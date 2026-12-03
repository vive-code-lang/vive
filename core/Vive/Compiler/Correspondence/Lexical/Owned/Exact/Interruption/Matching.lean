-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption.Physical

/-!
# Matching an interrupted request

The last lexical action is the prepared request that encounters
the interruption. Before that request every preceding reply,
nested invocation and state is identical on both sides.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption

open Core Reference Marked
open Paths (Location Focus Event Walk Active Move)
open Provider (Incident Blocked Interrupted Interrupts)

variable {g : Checked} {ctx : Session g σ} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

theorem At.reason (stop : At p ctx a origin ks) (family : Family p g) (live : Active p ctx a) :
    Reason p (SupplyFailure g ctx.policy ctx.oracle) (a.expose p) origin := by
  obtain ⟨member⟩ := live.checked
  have past := live.running
  cases stop with
  | native fetch prep found leaf ext absent =>
    exact .call (member.invoked family.aligned past fetch prep found) ext (.native found leaf absent)
  | worker fetch prep found local_ ext interrupted =>
    exact .call (member.invoked family.aligned past fetch prep found) ext (.worker found local_ interrupted)
  | item fetch _ invalid => exact .item (member.replaced family.aligned past fetch) invalid
  | text fetch invalid => exact .text (member.compared family.aligned past fetch) invalid

theorem Explained.source (cut : Explained p ctx a events origin ks) (family : Family p g) (live : Active p ctx a) :
    Observed p ctx (a.expose p) events origin := by
  induction cut with
  | here stop => exact (stop.reason family live).here
  | quiet move _ ih => exact ih (live.advance move)
  | go act vis _ ih =>
    exact Reaches.cons (act.source family live vis) (ih (act.active family live vis))

private theorem locate (reason : Reason p (SupplyFailure g ctx.policy ctx.oracle) (a.expose p) origin)
    (family : Family p g) (live : Active p ctx a) : Occurs p ctx a [] origin := by
  have site {point} := (live.next_iff family (point := point)).mp
  cases reason with
  | call req ext issue =>
    obtain ⟨j,t,path,bound⟩ := site req
    cases bound with
    | call fetch prep _ =>
      cases issue with
      | worker found local_ fails =>
        exact ⟨_,.quiet path (.here (.worker fetch prep found local_ ext fails))⟩
      | native found leaf absent =>
        exact ⟨[],.quiet path (.here (.native fetch prep found leaf ext absent))⟩
  | item req bad =>
    obtain ⟨j,t,path,bound⟩ := site req
    cases bound with
    | item fetch diff => exact ⟨[],.quiet path (.here (.item fetch diff bad))⟩
  | text req bad =>
    obtain ⟨j,t,path,bound⟩ := site req
    cases bound with
    | text fetch => exact ⟨[],.quiet path (.here (.text fetch bad))⟩

theorem Occurs.walk (cut : Occurs p ctx b [] origin) (trail : Walk (Paths.Step p ctx) a events b) :
    Occurs p ctx a events origin := by
  induction trail with
  | here => exact cut
  | cons move _ ih =>
    obtain ⟨_,ex⟩ := ih cut
    obtain ⟨_,_,_,path,act,vis,rfl⟩ := move
    exact ⟨_,.quiet path (.go act vis ex)⟩

theorem observed_iff (family : Family p g) (live : Active p ctx a) :
    Observed p ctx (a.expose p) events origin ↔ Occurs p ctx a events origin := by
  constructor
  · rintro ⟨trail,reason⟩
    obtain ⟨b,path,eq⟩ := trail.target family live rfl
    rw [← eq] at reason
    exact (locate reason family (path.active family live)).walk path
  · rintro ⟨_,proof⟩
    exact proof.source family live

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption
