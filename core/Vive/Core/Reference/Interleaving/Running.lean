-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Worker
import Vive.Core.Reference.Scheduler.Execution
import Vive.Core.Reference.ParallelReturn
import Vive.Core.ReferenceHistory

namespace Vive.Core.Reference.Interleaving
open Scheduler (Activation World Task)

theorem hit {q : CheckedProc} {pc : Nat} {ins : Instr} (site : q.code[pc]? = some ins) : q.code[pc]! = ins := by
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,site,Option.getD_some]

theorem Rule.runs {a : Activation} (rule : Rule entry row op edges)
    (atPC : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (ran : runOp policy a.frame.slots w.memory op = .ok out) :
    ∃ banks, Scheduler.active p cfg policy a w = .ok
      (.active {a with frame := {a.frame with pc := if out.ok then y else n, slots := out.slots}, banks},
       {w with memory := out.mem}) := by
  have selected := hit atPC
  cases rule <;>
    simp [Scheduler.active,Scheduler.advanceFrame,selected,Machine.advance,atPC,ran,bind,Except.bind,pure,Except.pure]
  case release => split <;> exact ⟨_,rfl⟩

structure Arrived (p : Checked) (policy : RunPolicy) (q : CheckedProc) (args slots : Slots) (ok : Bool) : Prop where
  finished : Finished p q args slots ok
  path : ∃ pc, History p policy q (entrySlots q args) pc slots ∧ q.code[pc]? = some (.ret ok)

theorem split : Scheduler.partition plainCut noGrants = .ok (noGrants,noGrants) := rfl
theorem rejoin : Scheduler.rejoin plainCut noGrants noGrants = .ok noGrants := rfl

def heldSlots (current : Slots) : List Machine.Continuation → Slots
  | [] => current
  | parent :: rest => heldSlots (current ++ parent.caller.slots) rest

def gather (caller : Slots) (arm : Parallel.Arm) : Slots :=
  (arm.slots.map fun i => caller[i]!).toArray

theorem gather_right (fork : Parallel.Site) (s xs : Slots) :
    gather (restoreArgs (moveArgs s fork.left.slots) fork.left.slots xs) fork.right = gather s fork.right := by
  unfold gather
  apply congrArg List.toArray
  apply List.map_congr_left
  intro i member
  have same := (ParallelReturn.sibling_captures fork s xs #[]).1 i member
  simp only [CallInventory.value_eq_join,same]

def suspend (a : Activation) (s : Parallel.Site) : Activation :=
  {a with frame := {a.frame with slots := moveArgs a.frame.slots (s.left.slots ++ s.right.slots)}}

def joined (a : Activation) (s : Parallel.Site) (l r : Bool) (xs ys : Slots) (banks : Array System.Row) : Activation :=
  let slots := restoreArgs (restoreArgs (suspend a s).frame.slots s.left.slots xs) s.right.slots ys
  {a with frame := {a.frame with slots,pc := s.continuation l r},banks}

def launches (policy : RunPolicy) (a : Activation) := policy.admitParallel || a.frame.proc.decl.body[a.frame.pc]!.totalFork

theorem serial_start (gate : serialGate total y n) (start : (allowed || total) = true) :
    (if allowed then y else n) = y := by
  cases allowed <;> simp_all [serialGate]

theorem enterCall (site : q.code[pc]? = some (.step (.call name ts xs ws) y n))
    (prepared : prepareCall slots xs ws = .ok (some (args,parents)))
    (found : Machine.findProc p name = .ok f) (plain : f.decl.nativeLeaf.isSome = false)
    (cut : Capabilities.callCut q pc f.decl = plainCut) :
    ∃ bs v, Scheduler.active p cfg policy ⟨⟨q,pc,slots⟩,stack,noGrants,banks,saved⟩ w =
      .ok (.active ⟨Machine.frame f args,
        ⟨⟨q,pc,moveArgs slots xs⟩,xs,parents,y,n⟩ :: stack,noGrants,bs,
        ⟨plainCut,noGrants,banks,xs,q.decl.body[pc]!.tailCall⟩ :: saved⟩,v) ∧ v.memory = w.memory := by
  simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,prepared,found,plain,
    Machine.frame,cut,split,bind,Except.bind,pure,Except.pure]
  exact ⟨_,_,⟨rfl,rfl⟩,rfl⟩

theorem refusedWindow (refused : prepareCall slots xs ws = .ok none) : (!ws.isEmpty) = true := by
  cases ws <;> first | rfl | rw [prepare_empty] at refused; cases refused

theorem rejectedCall (site : q.code[pc]? = some (.step (.call name ts xs ws) y n))
    (refused : prepareCall slots xs ws = .ok none) :
    Scheduler.active p cfg policy ⟨⟨q,pc,slots⟩,stack,noGrants,banks,saved⟩ w =
      .ok (.active ⟨⟨q,n,slots⟩,stack,noGrants,banks,saved⟩,w) := by
  have nonempty : ws.isEmpty = false := by simpa using refusedWindow refused
  simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,refused,nonempty,bind,Except.bind,pure,Except.pure]

theorem ordinaryReturn (site : q.code[pc]? = some (.ret ok)) :
    ∃ bs, Scheduler.active p cfg policy ⟨⟨q,pc,slots⟩,⟨⟨parent,i,parked⟩,xs,[],y,n⟩ :: stack,
      noGrants,banks,⟨plainCut,noGrants,ret,xs,tail⟩ :: saved⟩ w =
      .ok (.active ⟨⟨parent,if ok then y else n,restoreArgs parked xs slots⟩,stack,noGrants,bs,saved⟩,w) := by
  cases tail <;> simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,restoreParents,
    rejoin,bind,Except.bind,pure,Except.pure]

theorem procedure (found : Machine.findProc p name = .ok f) :
    p.procs.find? (·.decl.name == name) = some f := by
  unfold Machine.findProc at found
  split at found <;> rename_i eq <;> cases found
  rwa [Checked.findProc?_eq] at eq

def ReturnedAt (p : Checked) (policy : RunPolicy) (q : CheckedProc) (args slots : Slots) (ok : Bool) : Prop :=
  ∃ pc, History p policy q (entrySlots q args) pc slots ∧ q.code[pc]? = some (.ret ok)

private theorem arrived {arm : Parallel.Arm} (found : Machine.findProc p arm.name = .ok child)
    (a : ReturnedAt p policy child (gather s arm) out tag)
    (before : History p policy q start pc s)
    (call : q.code[pc]? = some (.step (.call arm.name types arm.slots []) yes no)) :
    History p policy q start (if tag then yes else no) (restoreArgs (moveArgs s arm.slots) arm.slots out) := by
  obtain ⟨pc',path,stop⟩ := a
  exact .call before call (prepare_empty _ _) (procedure found) path stop

def Replays (q : CheckedProc) (trace : Nat → Slots → Prop) (arm : Parallel.Arm) (before out : Slots) (ok : Bool) :=
  ∀ pc types y n slots, q.code[pc]? = some (.step (.call arm.name types arm.slots []) y n) →
    trace pc slots → gather slots arm = gather before arm →
    trace (if ok then y else n) (restoreArgs (moveArgs slots arm.slots) arm.slots out)

/-- Reconstruct caller slots from the two actual returns. The right
    child observes identical arguments before and after the left. -/
theorem replayJoin {trace : Nat → Slots → Prop} (site : Parallel.site q pc = .ok fork)
    (enter : ∀ i j, q.code[pc]? = some (.step .joinStart i j) → trace i s)
    (left : Replays q trace fork.left s xs l) (right : Replays q trace fork.right s ys r) :
    trace (fork.continuation l r)
      (restoreArgs (restoreArgs (moveArgs s (fork.left.slots ++ fork.right.slots)) fork.left.slots xs) fork.right.slots ys) := by
  obtain ⟨_,gate,⟨_,lh⟩,⟨_,yes,no⟩⟩ := ParallelReturn.site_calls _ _ _ site
  let after := restoreArgs (moveArgs s fork.left.slots) fork.left.slots xs
  have unchanged : gather after fork.right = gather s fork.right := gather_right fork s xs
  have mid := left _ _ _ _ _ lh (enter _ _ gate) rfl
  rw [ParallelReturn.joined_slots]
  cases l
  · exact right _ _ _ _ after no mid unchanged
  · exact right _ _ _ _ after yes mid unchanged

/-- Project an arbitrary nested scheduler join to ordinary frame history.
    The workers need not share a serial memory history. -/
theorem completed (site : Parallel.site q pc = .ok fork)
    (launch : (if policy.admitParallel then fork.leftPC else fork.unstarted) = fork.leftPC)
    (past : History p policy q start pc s)
    (lf : Machine.findProc p fork.left.name = .ok lp) (rf : Machine.findProc p fork.right.name = .ok rp)
    (left : ReturnedAt p policy lp (gather s fork.left) xs l)
    (right : ReturnedAt p policy rp (gather s fork.right) ys r) :
    History p policy q start (fork.continuation l r)
      (restoreArgs (restoreArgs (moveArgs s (fork.left.slots ++ fork.right.slots)) fork.left.slots xs) fork.right.slots ys) := by
  apply replayJoin (trace := History p policy q start) site
  · intro _ _ gate
    cases gate.symm.trans (ParallelReturn.site_calls _ _ _ site).2.1
    have take := History.op past gate (m := {}) (out := ⟨policy.admitParallel,s,{}⟩) rfl
    simpa only [launch] using take
  · intro _ _ _ _ _ call before same
    exact arrived lf (same.symm ▸ left) before call
  · intro _ _ _ _ _ call before same
    exact arrived rf (same.symm ▸ right) before call

theorem rejected (site : q.code[pc]? = some (.step .joinStart yes no))
    (deny : policy.admitParallel = false) (past : History p policy q start pc s) :
    History p policy q start no s := by
  have take := History.op past site (m := {}) (out := ⟨policy.admitParallel,s,{}⟩) rfl
  simpa only [deny,Bool.false_eq_true,if_false] using take

theorem launchAt {a : Activation} (site : Parallel.site a.frame.proc a.frame.pc = .ok fork)
    (lf : Machine.findProc p fork.left.name = .ok lp) (rf : Machine.findProc p fork.right.name = .ok rp)
    (cut : Capabilities.forkCut a.frame.proc fork lp.decl rp.decl = plainCut)
    (authority : a.held = noGrants) (allowed : launches policy a = true) :
    ∃ l r n, Scheduler.step p cfg policy tick w (.active a) =
      .ok (.joining (suspend a fork) fork plainCut
        (.active {frame := Machine.frame lp (gather a.frame.slots fork.left),held := noGrants,banks := l})
        (.active {frame := Machine.frame rp (gather a.frame.slots fork.right),held := noGrants,banks := r}),n) ∧
          n.memory = w.memory := by
  have gate := hit (ParallelReturn.site_calls _ _ _ site).2.1
  have allow : (!policy.admitParallel && !a.frame.proc.decl.body[a.frame.pc]!.totalFork) = false := by
    simpa [launches,← Bool.not_or] using allowed
  simp only [Scheduler.step,Scheduler.visit,Scheduler.active,gate,allow,Bool.false_eq_true,if_false,
    site,lf,rf,Machine.frame,cut,suspend,authority,split,bind,Except.bind,pure,Except.pure]
  exact ⟨_,_,_,rfl,rfl⟩

inductive Ordinary : Task → Prop where
  | active : Ordinary (.active a)
  | joining : Ordinary (.joining a fork cut left right)
  | done : Ordinary (.returned (.returned tag slots) noGrants banks)

/-- One recursive scheduler choice either joins two complete frames or
    advances one child, leaving the other in place. -/
inductive Choice (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (tick : Nat)
    (w : World) (a : Activation) (fork : Parallel.Site) (left right : Task) : Result (Task × World) → Prop
  | done (l : left = .returned (.returned x xs) noGrants lb) (r : right = .returned (.returned y ys) noGrants rb) :
      Choice p cfg policy tick w a fork left right (.ok (.active (joined a fork x y xs ys banks),w))
  | runLeft : Choice p cfg policy tick w a fork left right (do
      let (t,n) ← Scheduler.step p cfg policy (tick/2) w left
      return (.joining (suspend a fork) fork plainCut t right,n))
  | runRight : Choice p cfg policy tick w a fork left right (do
      let (t,n) ← Scheduler.step p cfg policy (tick/2) w right
      return (.joining (suspend a fork) fork plainCut left t,n))

theorem choose {a : Activation} (authority : a.held = noGrants) (left : Ordinary l) (right : Ordinary r) :
    Choice p cfg policy tick w a fork l r
      (Scheduler.step p cfg policy tick w (.joining (suspend a fork) fork plainCut l r)) := by
  cases left <;> cases right
  case done.done =>
    rw [Scheduler.step,Scheduler.visit]
    simp only [rejoin,bind,Except.bind,pure,Except.pure]
    obtain ⟨frame,stack,held,banks,saved⟩ := a
    cases authority
    exact .done rfl rfl
  all_goals first | exact .runLeft | exact .runRight |
    (rw [Scheduler.step,Scheduler.visit] <;> try {intros; contradiction}; split <;> first | exact .runLeft | exact .runRight)

end Vive.Core.Reference.Interleaving
