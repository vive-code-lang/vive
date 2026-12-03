-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Ticks
import Vive.Compiler.Optimization.Banks.Transfer

/-! Identify the exact continuations pushed by a local call, including
the grant cut, suspended bank vector and tail-call handoff. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {p q : Checked} {a b : Context} {c d : CheckedProc} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}
variable {full : Mask}
variable {args : List Nat} {ok : Bool} {cut : Standard.Cut} {kept : Standard.Local}
variable {u : Slots} {l r : Rows} {tail : Bool}

def Context.call (caller : Context) (callee : CheckedProc) (pc : Nat) (s : Slots)
    (args : List Nat) (y n : Nat) (cut : Standard.Cut) (kept : Standard.Local) (banks : Rows) (tail : Bool) : Context :=
  { proc := callee
    stack := ⟨⟨caller.proc,pc,moveArgs s args⟩,args,[],y,n⟩ :: caller.stack
    saved := ⟨cut,kept,banks,args,tail⟩ :: caller.saved }

def actuals (s : Slots) (args : List Nat) := (args.map fun i => s[i]!).toArray

def returned (caller : Slots) (args : List Nat) (out : Slots) := restoreArgs (moveArgs caller args) args out

def tailGrants (tail : Bool) (prior both : Standard.Local) :=
  if tail then ((both.1.1,{prior.1.2 with owned := both.1.2.owned}),both.2) else both

theorem call_tick (site : a.proc.code[pc]? = some (.step (.call name types args []) y n))
    (child_ : p.findProc? name = some c) (ordinary : c.decl.nativeLeaf = none) :
    tick p cfg policy i (state a pc s held ls w) =
      let cut := Capabilities.callCut a.proc pc c.decl
      let tail := a.proc.decl.body[pc]!.tailCall
      (partition cut held).toOption.bind fun (passed,retained) =>
        let (banks,next) := privateBanks w (child ls args) c.decl.locals.length
        state (a.call c pc s args y n cut retained ls tail) 0 (entrySlots c (actuals s args)) passed banks next := by
  have found : Machine.findProc p name = .ok c := by unfold Machine.findProc; rw [child_]
  rw [active_tick]
  simp only [atFrame,Scheduler.active,hit site,Scheduler.advanceFrame,Machine.advance,site,allocation?,
    prepare_empty,found,ordinary,Option.isSome_none,Bool.false_eq_true,if_false,
    bind,Except.bind,pure,Except.pure,Machine.frame,List.isEmpty_nil,Bool.not_true,Bool.false_and]
  cases partition (Capabilities.callCut a.proc pc c.decl) held <;> rfl

theorem resume_tick (site : c.code[k]? = some (.ret ok)) :
    tick p cfg policy i (state (a.call c pc s args y n cut kept ls tail) k u held l w) =
      (rejoin cut held kept).toOption.bind fun both =>
        state a (if ok then y else n) (returned s args u) (tailGrants tail held both) (reassign ls args l) w := by
  rw [active_tick]
  simp only [atFrame,Scheduler.active,hit site,Scheduler.advanceFrame,Machine.advance,site,allocation?,
    Context.call,bind,Except.bind,pure,Except.pure]
  cases rejoin cut held kept <;> rfl

theorem Callee.label (f : Callee p q env m) : f.after.decl.name = m.1 := by
  have hit := f.target
  rw [Checked.findProc?_eq] at hit
  simpa using List.find?_some hit

theorem locals (h : Correspondence.Link.SameFrame c.decl d.decl) : c.decl.locals.length = d.decl.locals.length := by
  simpa using congrArg Array.size h.2.2.2.2

theorem Match.enter (h : Match env policy a.proc b.proc pc full s ls rs) (passed : Inward args full (env.bound d))
    (installed : Correspondence.Frame.Homes.Holds (env.worker d.decl.name).seed (entrySlots c (actuals s args)))
    (layout : Correspondence.Link.SameFrame c.decl d.decl) (arity : c.decl.args.length = args.length) :
    Match env policy c d 0 (env.bound d) (entrySlots c (actuals s args))
      (privateBanks w (child ls args) c.decl.locals.length).1 (privateBanks w (child rs args) c.decl.locals.length).1 := by
  have width : (entrySlots c (actuals s args)).size = c.decl.slots.length := by simp [entrySlots,actuals,Proc.slots,arity]
  refine ⟨.entry,width,?_,private_keys (child_keys h.same),h.fresh.child passed,_,?_,installed,.entry⟩
  · simp [entrySlots,actuals,privateBanks,child_size]
  · rw [width]; simp [Proc.slots,layout.1,locals layout]

theorem Match.resume (h : Match env policy a.proc b.proc pc full s ls rs)
    (site : b.proc.code[pc]? = some (.step (.call name types args []) y n))
    (status : env.mayReturn name ok) (out : keys l = keys r) (quiet : Empty (keys l) inner) (back : Outward args inner (env.bound b.proc)) :
    Match env policy a.proc b.proc (if ok then y else n) (env.bound b.proc ++ full) (returned s args u) (reassign ls args l) (reassign rs args r) := by
  have size : (returned s args u).size = s.size := by simp [returned,restoreArgs_size,moveArgs_size]
  exact ⟨h.seen.resumed site status,size.trans h.width,by rw [reassign_size,size,h.banks],
    reassign_keys h.same out,h.fresh.reassigned quiet back,h.history.step (.call site ok u)⟩

theorem Callee.permitted (f : Callee p q env m) : Allowed env f.after m.1 := by
  intro _ _ _ seen site
  simpa only [f.label] using f.accepted.allowed seen site

end Vive.Compiler.Optimization.Banks
