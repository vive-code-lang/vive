-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Hosted.Dispatch

/-! A selected external leaf determines the only service consulted
    at its call site. A failed window preflight remains an ordinary
    transition under any choice of service. -/
namespace ViveProofs.Renderer.Hosted
open Vive.Core Reference Reference.Machine

def received (f : CheckedProc) (s : Slots) (ids : List Nat) (parents : List (Nat × ByteView)) (y n : Nat)
    (ks : List Continuation) (r : Effect) : Next :=
  .next ⟨f,if r.ok then y else n,restoreArgs (moveArgs s ids) ids (restoreParents parents r.slots)⟩ ks r.mem

variable {p : Checked} {f q : CheckedProc} {pc : Nat} {s args : Slots}
variable {policy : RunPolicy} {ks : List Machine.Continuation} {m : Memory} {st final : σ}
variable (hit : f.code[pc]? = some (.step (.call name ts ids ws) y n))
  (find_ : p.findProc? name = some q) (native : q.decl.nativeLeaf = some leaf)
include hit find_ native

theorem issued_step {svc : Provider.Oracle σ} (opened : prepareCall s ids ws = .ok (some (args,parents))) :
    Provider.Step p policy svc ⟨f,pc,s⟩ ks m st next final ↔
      ∃ out, svc leaf args m st out final ∧ next = received f s ids parents y n ks out := by
  have found : Machine.findProc p name = .ok q := by rw [Machine.findProc,find_]
  constructor
  · intro src
    cases src with
    | ordinary h => simp [Machine.advance,hit,opened,found,native,bind,Except.bind,throw] at h
    | foreign call =>
      cases call with
      | dispatch site pre target op got =>
        cases Option.some.inj (hit.symm.trans site)
        cases Except.ok.inj (found.symm.trans target)
        cases Option.some.inj (native.symm.trans op)
        rw [opened] at pre
        cases pre
        exact ⟨_,got,rfl⟩
  · rintro ⟨out,got,rfl⟩
    exact .foreign (.dispatch hit opened found native got)

private theorem offered {svc other : Provider.Oracle σ} (eq : svc leaf = other leaf)
    (h : Provider.Step p policy svc ⟨f,pc,s⟩ ks m st next final) :
    Provider.Step p policy other ⟨f,pc,s⟩ ks m st next final := by
  cases h with
  | ordinary r => exact .ordinary r
  | foreign r =>
    cases r with | dispatch site pre target op got =>
      cases Option.some.inj (hit.symm.trans site)
      obtain ⟨out,reply,done⟩ := (issued_step (policy := policy) hit find_ native pre).mp (.foreign (.dispatch site pre target op got))
      rw [eq] at reply
      exact (issued_step (policy := policy) hit find_ native pre).mpr ⟨out,reply,done⟩

theorem same_service {svc other : Provider.Oracle σ} (eq : svc leaf = other leaf) :
    Provider.Step p policy svc ⟨f,pc,s⟩ ks m st next final ↔ Provider.Step p policy other ⟨f,pc,s⟩ ks m st next final :=
  ⟨offered hit find_ native eq,offered hit find_ native eq.symm⟩

end ViveProofs.Renderer.Hosted
