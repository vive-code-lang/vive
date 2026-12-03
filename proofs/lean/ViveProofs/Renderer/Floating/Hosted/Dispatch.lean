-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Hosted.Leave
import ViveProofs.Renderer.Floating.Group.Step

/-!
# One paired provider step at an active numeric call

The call-site reader recovers the actual source and target
instructions. Matching the C worker symbol selects the declared
handler and its typed frame. Each source reply corresponds to a
target reply with the same state and the matching outgoing cells.
Both executions resume at the continuation for its status.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference
open Reference.SlotTransfer
open Native.FloatingC.Hosted (Site resume)
open Native.FloatingC.Group (Member)
open Native.FloatingC.Flow (Request request_spec)
open Vive.C.Scalar (Store)
open Vive.C.Floating.Hosted (Pending pending)
open Group (Here)
open Ambient

abbrev Source (p : Checked) (policy : RunPolicy) (host : Environment p σ) := Provider.Step p policy host.serve
abbrev Target (u : Vive.C.TranslationUnit) (platform : Vive.C.Floating.Platform) (host : Environment p σ) :=
  Vive.C.Floating.Hosted.Step u.definitions platform host.toServices

variable {p : Checked} {u : Vive.C.TranslationUnit} {f : Member p u} {r : Request}
variable {pc : Nat} {s : Slots} {store : Store}

abbrev Response (site : Site f r) (host : Environment p σ) (s : Slots) :=
  host.serve site.leaf.native (actuals s r.args)

abbrev sourceReturn (f : Member p u) (r : Request) (s : Slots) (out : Effect) :=
  Group.Frame f (resume r out.ok) (restored s r.args out.slots)

theorem source_step (site : Site f r) (fetch : f.request pc = some r) :
    Source p policy host (Group.Frame f pc s) stack mem start next stop ↔
      ∃ out, Response site host s mem start out stop ∧ next = .next (sourceReturn f r s out) stack out.mem := by
  have found : Machine.findProc p r.name = .ok site.leaf.proc := by rw [Machine.findProc,site.leaf.selected]
  have hit := (request_spec fetch).1
  constructor
  · intro step
    cases step with
    | ordinary done =>
      simp [Machine.advance,hit,SlotTransfer.prepare,found,site.leaf.declared,bind,Except.bind,throw] at done
    | foreign step =>
      cases step with
      | dispatch ins ready selected native called =>
        cases Option.some.inj (hit.symm.trans ins)
        cases Except.ok.inj (found.symm.trans selected)
        cases Option.some.inj (site.leaf.declared.symm.trans native)
        rw [SlotTransfer.prepare] at ready
        cases ready
        exact ⟨_,called,rfl⟩
  · rintro ⟨out,called,rfl⟩
    exact .foreign (.dispatch (parents := []) hit SlotTransfer.prepare found site.leaf.declared called)

def request (site : Site f r) (store : Store) (stack : List Vive.C.Floating.Program.Saved) : Pending :=
  ⟨f.worker,stack,store,r.site,site.leaf.handler⟩

theorem awaiting (site : Site f r) (fetch : f.request pc = some r) :
    pending u.definitions (Group.state f pc store parents) = some (request site store parents) := by
  simp [pending,Group.state,(request_spec fetch).2,site.terminal,site.leaf.resolved,guard,request]

theorem target_step {site : Site f r} (valid : site.Valid) (fetch : f.request pc = some r) (here : Here f pc s store)
    (env : Environment p σ) :
    Target u platform env (Group.state f pc store parents) start next stop ↔
      ∃ ok ret, site.leaf.handler.Run env.toServices (transferred site store) start ok ret stop ∧
        next = Group.state f (resume r ok) (delivered site store ret) parents := by
  have req := awaiting (parents := parents) (store := store) site fetch
  have pass : r.site.accepts site.leaf.handler.params f.worker.address store := (enter valid fetch here).passes
  simp only [Target,Vive.C.Floating.Hosted.Step,req,Pending.step]
  change (r.site.accepts site.leaf.handler.params f.worker.address store ∧
    ∃ ok ret, site.leaf.handler.Run env.toServices (transferred site store) start ok ret stop ∧
      next = (request site store parents).restore ok ret) ↔ _
  rw [and_iff_right pass]
  simp only [request,Pending.restore,(valid.label _).1]
  rfl

end ViveProofs.Renderer.Floating.Hosted
