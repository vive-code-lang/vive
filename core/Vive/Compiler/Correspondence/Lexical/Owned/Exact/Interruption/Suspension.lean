-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption.Explanation
import Vive.Core.Reference.FrameOccupancy.Moving

/-!
# Retained callers suspended at an opaque fault

Replay the public prefix to identify the original invocations,
their earlier replies, current states and the operands transferred
by each pending call. Their order is innermost first. A checked
handoff identifies the physical frame at that call and the exact
cells moved to its callee.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption

open Core Reference Marked
open Paths (Location Focus Event Walk Active Move)
open Provider (Incident Blocked Interrupted Interrupts)

variable {g : Checked} {ctx : Session g σ} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

structure Pending (σ : Type) where
  caller : Focus σ
  target : Target
  actual : Slots

def callers (a : Focus σ) (origin : Origin σ) : List (Event σ) → List (Pending σ)
  | [] => [⟨a,origin.target,origin.actual⟩]
  | .reply reply _ n k :: tail => callers (a.received reply n k) origin tail
  | .enter name xs :: tail => callers (.start name xs a.mem a.host) origin tail ++ [⟨a,.procedure name,xs⟩]

structure Handoff (σ : Type) where
  site : Location σ
  target : String
  cells : List Nat
  yes : Nat
  no : Nat

namespace Handoff

def args (h : Handoff σ) := (h.cells.map (fun i => h.site.slots[i]!)).toArray

def source (p : Program) (h : Handoff σ) : Pending σ := ⟨h.site.expose p,.procedure h.target,h.args⟩

def save (h : Handoff σ) := Provider.save h.site.frame h.cells [] h.yes h.no

def Valid (p : Program) (ctx : Session g σ) (h : Handoff σ) :=
  Active p ctx h.site ∧ ∃ ts, h.site.proc.code[h.site.pc]? = some (.step (.call h.target ts h.cells []) h.yes h.no)

theorem left (h : Handoff σ) (i : Nat) :
    h.save.caller.slots[i]! = if i ∈ h.cells then none else h.site.slots[i]! :=
  Reference.Ownership.move_at h.site.slots h.cells i

theorem available {args : List Nat} (live : Active p ctx a) (fetch : a.proc.code[a.pc]? = some (.step (.call name ts args ws) y z))
    (prep : prepareCall a.slots args ws = .ok (some (actual,parents))) :
    ∃ h : Handoff σ, h.Valid p ctx ∧ h.source p = ⟨a.expose p,.procedure name,actual⟩ ∧
      h.save = Provider.save a.frame args parents y z := by
  obtain ⟨member⟩ := live.checked
  cases member.instruction fetch with
  | primitive valid => contradiction
  | call =>
    rw [prepare_empty] at prep
    cases prep
    exact ⟨⟨a,name,args,y,z⟩,⟨live,ts,fetch⟩,rfl,rfl⟩
end Handoff

def Paired (p : Program) (ctx : Session g σ) (pending : List (Pending σ)) (ks : Stack) :=
  ∃ hs : List (Handoff σ), (∀ h ∈ hs, h.Valid p ctx) ∧ hs.map (Handoff.source p) = pending ∧ hs.map Handoff.save = ks

private theorem Paired.one (h : Handoff σ) (valid : h.Valid p ctx) : Paired p ctx [h.source p] [h.save] :=
  ⟨[h],by simpa,rfl,rfl⟩

private theorem Paired.add (has : Paired p ctx pending ks) (h : Handoff σ) (valid : h.Valid p ctx) :
    Paired p ctx (pending ++ [h.source p]) (ks ++ [h.save]) := by
  obtain ⟨heads,vs,rfl,rfl⟩ := has
  refine ⟨heads ++ [h],?_,by simp,by simp⟩
  intro x mem
  rcases List.mem_append.mp mem with m | m
  · exact vs x m
  · simpa using (List.mem_singleton.mp m ▸ valid)

theorem At.paired (at_ : At p ctx a origin ks) (live : Active p ctx a) (cause : origin.cause = .fault why) :
    Paired p ctx (callers (a.expose p) origin []) ks := by
  cases at_ with
  | item => cases cause
  | text => cases cause
  | native => cases cause
  | worker fetch prep _ _ _ _ =>
    obtain ⟨h,valid,source,save⟩ := Handoff.available live fetch prep
    simpa [callers,source,save] using Paired.one h valid

theorem Explained.paired (cut : Explained p ctx a events origin ks) (family : Family p g)
    (live : Active p ctx a) (cause : origin.cause = .fault why) :
    Paired p ctx (callers (a.expose p) origin events) ks := by
  induction cut with
  | here at_ => exact at_.paired live cause
  | quiet move _ ih => exact ih (live.advance move) cause
  | go move vis _ ih =>
    have rest := ih (move.active family live vis) cause
    cases move with
    | enter fetch prep _ _ =>
      obtain ⟨h,valid,source,save⟩ := Handoff.available live fetch prep
      rw [suspended_enter fetch prep]
      simpa [Paths.Event.expose,callers,source,save] using rest.add h valid
    | reply fetch prep ran => simpa [suspended,callers] using rest
    | op fetch ran event => simpa [suspended,callers] using rest

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption
