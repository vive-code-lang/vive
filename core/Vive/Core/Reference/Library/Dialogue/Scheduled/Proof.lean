-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Scheduled.Route

/-! Derive a projected dialogue at a checked ordinary call or
    branch. The child receives the fields gathered by preflight
    and its public writes restore the actual suspended frame. -/
namespace Vive.Core.Reference.Library.Dialogue.Scheduled

open Interleaving.CallTree (Eval Observe Quiet)
open Interleaving.Hosted (Driver)
open Vive.Memory (Interleave)
variable {o : Observe α} {d : Driver σ} {e : Env}

variable {q : CheckedProc} {s : Cells} {end_ : Ending α} {layout : Replies}

abbrev At (o : Observe α) (p : Checked) (q : CheckedProc) (pc : Nat) (s : Cells) (end_ : Ending α) :=
  Plan o p (site q pc s) end_

def Probe.plan (h : Probe world p q start) (silent : Quiet o) (after : At o p q h.pc h.slots end_) :
    Plan o p start end_ := ⟨after.route,fun given run => after.covers given (h.reaches silent _ run)⟩

def return_ : Ending α := fun _ _ b s xs tag out => xs = [] ∧ tag = b ∧ Prefix s out

def Plan.done (here : q.code[pc]? = some (.ret b)) (size : Nat) : At o p q pc s return_ where
  route := .done b (s.toList.take size).toArray
  covers := by
    intro σ d e post log tag out except given run
    obtain ⟨rfl,rfl,rfl⟩ := run.finished here
    apply Exception.normal
    refine ⟨[],[],_,_,rfl,given,rfl,rfl,?_⟩
    simp [Prefix,site,Adapter.site,Env.slots,Adapter.Env.slots]

def Plan.branch (here : q.code[pc]? = some (.step (.cmp test a b) y n)) (silent : Quiet o)
    (left : s.number? a = some lhs) (right : s.number? b = some rhs)
    (yes : At o p q y s end_) (no : At o p q n s end_) : At o p q pc s end_ where
  route := .branch ⟨test,lhs,rhs⟩ yes.route no.route
  covers := by
    intro σ d e post log tag out except given run
    let c : Condition := ⟨test,lhs,rhs⟩
    have op : runOp e.policy ((world e).slots s) e.mem (.cmp test a b) =
        .ok ⟨c.holds e,(world e).slots s,e.mem⟩ := by
      simp only [runOp,Adapter.Env.arg _ left,Adapter.Env.arg _ right,Condition.holds,c,
        bind,Except.bind,pure,Except.pure]
    have next := Eval.after (f := site q pc s e) (policy := e.policy) here rfl silent op run
    cases decision : c.holds e <;> simp only [Needs,decision,c,Bool.false_eq_true,↓reduceIte] at next given
    · exact no.covers given next
    · exact yes.covers given next

abbrev After (o : Observe α) (p : Checked) (q : CheckedProc) (s : Cells) (args : List Nat) (y n : Nat)
    (layout : Replies) (end_ : Ending α) (ok : Bool) := At o p q (if ok then y else n) ((layout.on ok).restore s args) end_

def Plan.call (here : q.code[pc]? = some (.step (.call name ts args []) y n))
    (found : Machine.findProc p name = .ok callee) (ordinary : callee.decl.nativeLeaf = none)
    (size : layout.covers args.length) (after : ∀ ok, After o p q s args y n layout end_ ok) : At o p q pc s end_ where
  route := .call (.procedure name) (s.gather args) layout (after true).route (after false).route
  covers := by
    intro σ d e post log tag out except given run
    obtain ⟨xs,ys,b,slots,rfl,came,tail⟩ := run.invoked here (prepared e s args) found ordinary
    apply Exception.then_ (given xs b slots ⟨callee,found,came⟩)
    rintro ⟨profile,next⟩
    have valid : Needs (calls o d p e.policy) (after b).route (e.bind slots e.mem) (prior post xs) (except.after xs) := by
      cases b <;> exact next
    have actual : (e.bind slots e.mem).slots ((layout.on b).restore s args) = _ :=
      Layout.restored (layout.length size b) profile
    refine Exception.map ?_ Then.prior
    apply (after b).covers (e := e.bind slots e.mem) valid
    change Eval _ _ _ _ ⟨_,_,(e.bind slots e.mem).slots ((layout.on b).restore s args)⟩ _ _ _
    rw [actual]
    exact tail

end Vive.Core.Reference.Library.Dialogue.Scheduled
