-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Creation.Port

/-! The allocation result determines whether the selected shared_new
    invokes its provider. A successful provider call publishes two
    handles. Refusal recovers the same payload and releases its slot. -/
namespace Vive.Core.Reference.Library.SharedCell.Creation

open Provider (Oracle Execution)
open Provider.Shared (Bank)
open Machine (Stop frame)
open Dialogue (visible)
variable {oracle : Oracle σ} {bank : σ → Bank} {c : Certificate p q}

def args (item : Value) : Slots := #[some item,none,none]
def handles (id : UInt64) : Slots := #[none,some (handle id),some (handle id)]
def refused (item : Value) := Stop.returned false (args item)
def result (item : Value) (out : Effect) := if out.ok then Stop.returned true (handles (identity out)) else refused item
def finalMem (out : Effect) := if out.ok then out.mem else dispose out.mem

def Returned (p : Checked) (q : CheckedProc) (oracle : Oracle σ) (policy : RunPolicy)
    (item : Value) (m : Memory) (h : σ) (stop : Stop) (mem : Memory) (k : σ) :=
  ∃ raw, Execution p policy oracle (frame q (args item)) [] m h raw mem k ∧ visible q.decl.args.length raw = stop

def initial (item : Value) (allow : (Reference.request policy mem 1).1 = ok) : Stage ok :=
  ⟨{key := 0,item,policy,mem,initial := mem},allow⟩

private def received (c : Certificate p q) (x : Stage true) (out : Effect) : Stage true :=
  ⟨{x.val with key := identity out,mem := out.mem,saved := (scope true x).slots c.ready.start.out},x.property⟩

theorem Certificate.denial (c : Certificate p q) (no : (Reference.request policy m 1).1 = false) :
    Returned p q oracle policy item m h stop mem k ↔ stop = refused item ∧ mem = (Reference.request policy m 1).2 ∧ k = h := by
  obtain ⟨slots,ran,values⟩ := c.denied.runs (initial item no)
  have vis : visible q.decl.args.length (.returned false slots) = refused item := by
    rw [← c.ready.arity false]
    exact Dialogue.visible_prefix values
  constructor
  · rintro ⟨raw,run,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := (Execution.ordinary_iff ran).mp run
    exact ⟨vis,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨_,Execution.of_exec ran,vis⟩

private theorem facts (c : Certificate p q) (x : Stage true) (out : Effect) :
    let e := scope true (received c x out)
    e.slots (spec.after out.ok).reply = reply x.val.item out ∧
    spec.result e out.ok = result x.val.item out ∧ e.memory (spec.after out.ok).final = finalMem out := by
  rcases out with ⟨ok,slots,mem⟩
  cases ok <;> exact ⟨rfl,rfl,rfl⟩

theorem Certificate.allocated (s : ProviderLaw c oracle bank item) (yes : (Reference.request policy m 1).1 = true) :
    Returned p q oracle policy item m h stop mem k ↔
      ∃ out, oracle (.external symbol) (sent item) (Reference.request policy m 1).2 h out k ∧
        transfer c.element item out (bank h) (bank k) ∧ stop = result item out ∧ mem = finalMem out := by
  let x := initial item yes
  have stable : spec.stutters (scope true x) oracle := by
    intro _ _ _ _ _ impossible
    cases impossible
  have receives : c.ready.replies x (received c x) oracle h := by
    intro n out k t
    obtain ⟨_,raw⟩ := t.once
    exact ⟨rfl,rfl,rfl,(s.respond raw).1.trans (facts c x out).1.symm⟩
  have runs := c.ready.runs (stop := stop) (mem := mem) (k := k) stable receives
  constructor
  · intro run
    obtain ⟨n,out,t,rfl,rfl⟩ := runs.mp run
    obtain ⟨_,raw⟩ := t.once
    exact ⟨out,raw,(s.respond raw).2,(facts c x out).2⟩
  · rintro ⟨out,raw,_,rfl,rfl⟩
    apply runs.mpr
    exact ⟨0,out,.stop raw (fun h => by cases h),(facts c x out).2.1.symm,(facts c x out).2.2.symm⟩

end Vive.Core.Reference.Library.SharedCell.Creation
