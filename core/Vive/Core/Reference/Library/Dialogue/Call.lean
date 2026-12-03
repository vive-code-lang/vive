-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Plan

/-! Replace one selected invocation by its checked reply profile.
    Requests made before and after it see the actual memory, host
    state, and argument cells supplied by that invocation. -/
namespace Vive.Core.Reference.Library.Dialogue

open Provider (Execution Continues)
open Machine (findProc)

theorem Replies.length {r : Replies} (h : r.covers n) (ok : Bool) : (r.on ok).size = n := by
  cases ok
  · exact h.2
  · exact h.1

abbrev Resume (p : Checked) (q : CheckedProc) (s : Cells) (args : List Nat) (y n : Nat) (stack : List Saved)
    (r : Replies) (ok : Bool) (ending : Ending := returned) :=
  Plan p q (if ok then y else n) ((r.on ok).restore s args) (stack.map Saved.prior) ending

variable {r : Replies} {q : CheckedProc} {s : Cells} {args : List Nat} {e : Env} {ending : Ending}

theorem Resume.continues (body : Resume p q s args y n stack r ok ending) (size : r.covers args.length)
    (valid : (r.on ok).holds (e.slots (s.gather args)) slots)
    (supplied : Supplied p oracle body.script (e.bind slots m) host) :
    Continues p e.policy oracle (Provider.save (site q pc s e) args [] y n) (e.stack stack)
        (.returned ok slots) m host stop mem final ↔
      Then ending p oracle body.script (e.bind slots m) host stop mem final := by
  have h := body.follows (stop := stop) (mem := mem) (final := final) supplied
  rw [Env.older] at h
  change Execution p e.policy oracle ⟨q,if ok then y else n,(e.bind slots m).slots ((r.on ok).restore s args)⟩
    (e.stack stack) m host stop mem final ↔ _ at h
  rw [Layout.restored (r.length size ok) valid] at h
  exact h

def Plan.call (loc : q.code[pc]? = some (.step (.call name types args []) y n))
    (found : findProc p name = .ok callee) (size : r.covers args.length)
    (after : ∀ ok, Resume p q s args y n stack r ok ending) :
    Plan p q pc s stack ending where
  script := .call (target name callee) (s.gather args) r (after true).script (after false).script
  follows := by
    intro σ oracle e host stop mem final given
    have selected (ok : Bool) : (if ok then (after true).script else (after false).script) =
        (after ok).script := by cases ok <;> rfl
    have more {answer m k} (ran : Invoked p oracle e host (target name callee) (s.gather args) answer m k) :
        ∃ ok slots, answer = .returned ok slots ∧ (r.on ok).holds (e.slots (s.gather args)) slots ∧
          Supplied p oracle (after ok).script (e.bind slots m) k := by
      obtain ⟨ok,slots,eq,h,more⟩ := given _ _ _ ran
      exact ⟨ok,slots,eq,h,by cases ok <;> exact more⟩
    rw [Execution.invoked (f := site q pc s e) loc (prepared e s args) found, Then.call]
    simp only [selected]
    constructor
    · rintro ⟨reply,m,k,call,rest⟩
      have ran := (invoked_at found).mpr call
      obtain ⟨ok,slots,rfl,h,ok_⟩ := more ran
      exact ⟨ok,slots,m,k,ran,h,((after ok).continues size h ok_).mp rest⟩
    · rintro ⟨ok,slots,m,k,ran,h,rest⟩
      obtain ⟨_,_,eq,_,ok_⟩ := more ran
      cases eq
      exact ⟨_,m,k,(invoked_at found).mp ran,((after ok).continues size h ok_).mpr rest⟩

end Vive.Core.Reference.Library.Dialogue
