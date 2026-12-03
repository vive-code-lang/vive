-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.State
import Vive.Core.Reference.ParallelReturn

/-! Local grant rules for ordinary edges, calls, and all five parallel
    continuations. The cut used at dispatch is read from the same site
    metadata as the static grant rule. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

open Typing (Arrives exits)
variable {id : Nat} {p : Checked} {plan : Plan p}

def plain : Op → Bool
  | .protocol .. | .joinStart | .call .. => false
  | _ => true

theorem Point.jump (point : Point plan id g d q pc x cursor) (site : q.code[pc]? = some (.jump dst)) :
    Point plan id g d q dst x cursor := by
  obtain ⟨_, held, edge⟩ := point.read site
  exact .at point.member edge held

theorem Point.next (point : Point plan id g d q pc x cursor) (site : q.code[pc]? = some (.step op yes no))
    (ordinary : plain op) (allowed : ok = true ∨ op.canTakeFailure) :
    Point plan id g d q (if ok then yes else no) x cursor := by
  obtain ⟨t, held, edge⟩ := point.read site
  have edges : Arrives q (plan.atProc q) yes t ∧ (op.canTakeFailure → Arrives q (plan.atProc q) no t) := by
    unfold Typing.Authorized at edge
    split at edge <;> rename_i eq <;> cases eq <;> first | exact edge | contradiction
  cases ok
  · exact .at point.member (edges.2 (allowed.resolve_left (by simp))) held
  · exact .at point.member edges.1 held

private theorem read_cut (q : CheckedProc) (pc : Nat) :
    q.decl.body[pc]!.grantCut = q.decl.body[pc]?.bind (·.grantCut) := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  cases q.decl.body[pc]? <;> rfl

private theorem total (q : CheckedProc) (pc : Nat) :
    q.decl.body[pc]!.totalFork = q.decl.body[pc]?.any (·.totalFork) := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  cases q.decl.body[pc]? <;> rfl

theorem find_proc (read : Machine.findProc p n = .ok q) : p.findProc? n = some q := by
  unfold Machine.findProc at read
  split at read <;> cases read
  assumption

private theorem member_of_find (found : p.findProc? n = some q) : q ∈ p.procs :=
  List.mem_of_find?_eq_some (by simpa only [Checked.findProc?_eq] using found)

private theorem proc_name (found : p.findProc? n = some q) : q.decl.name = n := by
  rw [Checked.findProc?_eq] at found
  have name := List.find?_some found
  exact eq_of_beq name

theorem Point.declined (point : Point plan id g d q pc x cursor)
    (site : q.code[pc]? = some (.step (.call name ts xs ws) yes no)) (preflight : ws ≠ []) :
    Point plan id g d q no x cursor := by
  obtain ⟨_, held, _, _, _, _, _, _, _, fail⟩ := point.read site
  exact .at point.member (fail (by simpa using preflight)) held

theorem Point.call (point : Point plan id g d q pc x cursor) (valid : (model id).world g)
    (site : q.code[pc]? = some (.step (.call name ts xs ws) yes no)) (found : p.findProc? name = some callee) :
    let k := Capabilities.callCut q pc callee.decl
    ∃ pass keep l r retained, Scheduler.partition k x = .ok (pass,keep) ∧
      (model id).family k d l r ∧ Point plan id g l callee 0 pass cursor ∧
      Held id r retained keep g cursor ∧ Resume plan q callee k retained yes no := by
  obtain ⟨t,held,_,target,parts,split,enter,faults,resume,_⟩ := point.read site
  cases found.symm.trans target
  simp only [Capabilities.callCut, read_cut]
  obtain ⟨pass,keep,l,r,run,family,left,right⟩ := held.partition valid split
  refine ⟨pass,keep,l,r,_,run,family,.start (member_of_find found) (left.widen enter),right,?_,resume⟩
  intro aware may
  rw [proc_name found] at may
  exact ⟨point.fault_rule site aware may, faults may⟩

private theorem Point.dispatch (point : Point plan id g d q pc x cursor)
    (site : q.code[pc]? = some (.step .joinStart yes no)) :
    ∃ s t, Parallel.site q pc = .ok s ∧ Held id d t x g cursor ∧ Typing.Fork p q (plan.atProc q) s t := by
  obtain ⟨_, held, _, lookup, grant⟩ := point.read site
  cases h : Parallel.site q pc <;> rw [h] at lookup
  · contradiction
  cases lookup
  exact ⟨_,_,rfl,held,grant⟩

theorem Point.unstarted (point : Point plan id g d q pc x cursor)
    (site : q.code[pc]? = some (.step .joinStart yes no)) (conditional : q.decl.body[pc]!.totalFork = false) :
    Point plan id g d q no x cursor := by
  obtain ⟨s,t,found,held,_,_,_,_,_,_,_,_,_,stays⟩ := point.dispatch site
  obtain ⟨gate,ins,_⟩ := ParallelReturn.site_calls q pc s found
  cases site.symm.trans ins
  exact .at point.member (stays (by simp [gate, ← total, conditional])) held

theorem Point.fork (point : Point plan id g d q pc x cursor) (valid : (model id).world g)
    (site : Parallel.site q pc = .ok s)
    (left : p.findProc? s.left.name = some a) (right : p.findProc? s.right.name = some b) :
    let k := Capabilities.forkCut q s a.decl b.decl
    ∃ l r u v, Scheduler.partition k x = .ok (u,v) ∧ (model id).family k d l r ∧
      Point plan id g l a 0 u cursor ∧ Point plan id g r b 0 v cursor ∧ Join plan q a b k s := by
  obtain ⟨_,ins,_⟩ := ParallelReturn.site_calls q pc s site
  obtain ⟨_,t,found,held,_,lf,_,rf,parts,split,enterL,enterR,done,_⟩ := point.dispatch ins
  cases site.symm.trans found
  cases left.symm.trans lf
  cases right.symm.trans rf
  simp only [Capabilities.forkCut, read_cut]
  obtain ⟨u,v,l,r,run,family,a,b⟩ := held.partition valid split
  refine ⟨l,r,u,v,run,family,.start (member_of_find left) (a.widen enterL),
    .start (member_of_find right) (b.widen enterR),?_,done⟩
  intro aware
  rw [proc_name left,proc_name right]
  exact point.fault_rule ins aware s (by simp [site,Except.toOption])

theorem Resume.rejoin (resume : Resume plan q callee k t yes no)
    (left : Held id l (exits callee.decl ok) x g cursor) (right : Held id r t y g cursor)
    (family : (model id).family k d l r) (valid : (model id).world g) (member : q ∈ p.procs) (tail) :
    ∃ z, Scheduler.rejoin k x y = .ok z ∧ Point plan id g d q (if ok then yes else no) (tailLocal tail x z) cursor := by
  obtain ⟨_,join,after⟩ := resume.ordinary ok
  obtain ⟨z,run,held⟩ := left.rejoin right family valid join
  exact ⟨z,run,.at member after (left.tailLocal held)⟩

theorem Join.rejoin (join : Join plan q lp rp k s)
    (left : Ready plan id g l lp (.returned (.returned a xs) u lb) cursor)
    (right : Ready plan id g r rp (.returned (.returned b ys) v rb) cursor)
    (family : (model id).family k d l r) (valid : (model id).world g) (member : q ∈ p.procs) :
    ∃ z, Scheduler.rejoin k u v = .ok z ∧ Point plan id g d q (s.continuation a b) z cursor := by
  obtain ⟨_,merge,after⟩ := join.merged a b
  obtain ⟨z,run,held⟩ := left.returned.rejoin right.returned family valid merge
  exact ⟨z,run,.at member after held⟩

end Vive.Core.Reference.Interleaving.Authority
