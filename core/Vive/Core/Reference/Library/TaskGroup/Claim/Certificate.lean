-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Claim.Reader
import Vive.Core.Reference.Library.Transfer.Law

/-! Check all paths of the source claim helper. On success the same
    index identifies the removed job, the ticket and the newly
    reserved position. Refusal preserves the complete input state. -/
namespace Vive.Core.Reference.Library.TaskGroup.Claim

open Adapter
open Provider (Oracle Execution)
open Dialogue (visible)

def inputs : State := #[.object .jobs,.object .arena,.vacant,.vacant]
def output (ok : Bool) : State :=
  if ok then #[.object .rest,.object .arena,.object .item,.word (.ref .index)] else inputs

abbrev Path (p : Checked) (q : CheckedProc) (more ok : Bool) :=
  Completion (@env more ok) p (entry (@env more ok) q inputs) 0 ok (output ok) (if ok then 1 else 0)

private def path? (p : Checked) (q : CheckedProc) (more ok : Bool) : Option (Path p q more ok) := do
  let c ← (reader more ok p).summarize? q inputs 0
  c.finish? ok (output ok) (if ok then 1 else 0)

structure Certificate (p : Checked) (q : CheckedProc) where
  size : q.decl.args.length = 4
  empty : Path p q false false
  refused : Path p q true false
  claimed : Path p q true true

def certify? (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  if h : q.decl.args.length = 4 then
    return ⟨h,←path? p q false false,←path? p q true false,←path? p q true true⟩
  none

private def path (c : Certificate p q) (r : Request) : Path p q r.more r.ok := by
  cases more : r.more
  · have no : r.ok = false := by simp [Request.ok,more]
    rw [no]; exact c.empty
  cases got : r.ok
  · exact c.refused
  · exact c.claimed

private theorem result {more : Bool} (r : Request) (x : Sample more r.ok) (same : x.val = r) :
    (env x).slots (output r.ok) = r.outputs ∧ (env x).memory (if r.ok then 1 else 0) = r.final := by
  rcases x with ⟨val,proof⟩
  change val = r at same
  subst val
  unfold Request.outputs output
  by_cases got : r.ok
  · simp only [if_pos got]; exact ⟨rfl,rfl⟩
  · simp only [if_neg got,Request.final]; exact ⟨rfl,rfl⟩

theorem Certificate.exec (c : Certificate p q) (r : Request) :
    ∃ fuel, Returns p r.policy fuel (Machine.frame q r.args) r.memory r.ok r.outputs r.final := by
  let x : Sample r.more r.ok := ⟨r,rfl,rfl⟩
  have h := (path c r).runs x
  obtain ⟨slots,mem⟩ := result r x rfl
  rw [slots,mem] at h
  exact ⟨_,h⟩

theorem Certificate.returns (c : Certificate p q) (r : Request) :
    (∃ raw, Execution p r.policy oracle (Machine.frame q r.args) [] r.memory h raw mem k ∧
      visible q.decl.args.length raw = stop) ↔
        stop = .returned r.ok r.outputs ∧ mem = r.final ∧ k = h := by
  obtain ⟨_,slots,done,seq⟩ := c.exec r
  have count : q.decl.args.length = r.outputs.size := by
    rw [c.size]
    unfold Request.outputs
    split <;> rfl
  rw [count]
  constructor
  · rintro ⟨raw,run,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := (Execution.ordinary_iff done).mp run
    exact ⟨Dialogue.visible_prefix seq,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨_,Execution.of_exec done,Dialogue.visible_prefix seq⟩

theorem Request.account {r : Request} (ok : r.ok) :
    r.jobs.size = r.index.toNat+1 ∧ r.jobs[r.index.toNat]? = some r.item ∧
    r.final = r.store (r.arena.setIfInBounds r.index.toNat .reserved) ∧
    r.arena[r.index.toNat]? = some .vacant ∧
    (r.final.arenas[r.pool]!)[r.index.toNat]? = some .reserved := by
  obtain ⟨more,avail⟩ := Request.precondition.mp ok
  rw [← index_toNat more] at avail
  have count : 0 < r.jobs.size := of_decide_eq_true more
  have inside := (Array.getElem?_eq_some_iff.mp avail).1
  have stored : r.final = r.store (r.arena.setIfInBounds r.index.toNat .reserved) := by
    simp [final,ok,reserved,Destination.claim?,avail]
  refine ⟨by rw [index_toNat more]; omega,selected more,stored,avail,?_⟩
  simp [stored,store,inside]

end Vive.Core.Reference.Library.TaskGroup.Claim
