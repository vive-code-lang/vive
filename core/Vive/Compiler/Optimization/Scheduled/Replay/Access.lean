-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.Replay.Burst
import Vive.Compiler.Optimization.Banks.PlainStack
import Vive.Compiler.Optimization.InlineAccess

/-! Recognize an internal helper that performs one checked load or
store and returns its status. The worker has no private allocations. -/
namespace Vive.Compiler.Optimization.Scheduled.Replay
open Core Reference Scheduler
open Interleaving (plainCut)
open Banks (Context atFrame state Rows)
variable {p : Checked} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {i : Nat}

structure Access (p : Checked) (a : CheckedProc) (pc : Nat) (name : String) (args : List Nat) (op : Op) where
  proc : CheckedProc
  action : ExactAccess
  yes : Nat
  no : Nat
  found : p.findProc? name = some proc
  local_ : proc.decl.nativeLeaf = none
  vacant : proc.decl.locals.length = 0
  plain : Capabilities.callCut a pc proc.decl = plainCut
  mapped : action.apply args = some op
  publication : InlineAccess.publishable action args a.decl.slots.length
  site : proc.code[0]? = some (.step (InlineAccess.operation action) yes no)
  success : proc.code[yes]? = some (.ret true)
  failure : proc.code[no]? = some (.ret false)

def access? (p : Checked) (a : CheckedProc) (pc : Nat) (name : String) (args : List Nat) (op : Op) :
    Option (Access p a pc name args op) := do
  match found : p.findProc? name with
  | none => none
  | some q =>
    match site : (q.code[0]? : Option Instr) with
    | some (.step action y n) =>
      let ⟨read,h⟩ ← InlineAccess.describe action
      if ok : q.decl.nativeLeaf.isNone ∧ q.decl.locals.length = 0 ∧ Capabilities.callCut a pc q.decl = plainCut ∧
          read.apply args = some op ∧ InlineAccess.publishable read args a.decl.slots.length ∧
          q.code[y]? = some (.ret true) ∧ q.code[n]? = some (.ret false) then
        let ⟨ordinary,empty,cut,same,output,yes,no⟩ := ok
        return ⟨q,read,y,n,found,Option.isNone_iff_eq_none.mp ordinary,empty,cut,same,output,by rwa [h],yes,no⟩
      none
    | _ => none

private theorem scalar (x : ExactAccess) : Banks.scalar (InlineAccess.operation x) := by
  obtain ⟨_,_,fmt,act⟩ := x
  cases act <;> cases fmt <;> rfl

private theorem retains (x : ExactAccess) : Banks.changes proc rows (InlineAccess.operation x) = rows := by
  obtain ⟨_,_,fmt,act⟩ := x
  cases act <;> cases fmt <;> rfl

private instance : Inhabited System.Row := ⟨System.Row.empty 0⟩

private theorem recovered (rows : Rows) (args : List Nat) : Banks.reassign rows args (Banks.child rows args) = rows := by
  unfold Banks.reassign
  apply List.foldlRecOn (motive := fun x => x = rows) _ _ rfl
  intro _ eq x mem
  obtain ⟨i,j⟩ := x
  have hit := List.mem_zipIdx_iff_getElem?.mp mem
  have value : (Banks.child rows args)[j]! = rows[i]! := by simp [Banks.child,hit]
  simp only [eq,value]
  by_cases inside : i < rows.size
  · simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,inside,getElem!_pos rows i inside]
  · simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,inside]

private theorem empty (rows : Rows) : privateBanks w rows 0 = (rows,w) := by simp [privateBanks]

open Banks Interleaving in
private theorem cycle (held : Standard.Local) (tail : Bool) :
    ∃ l r lr, Scheduler.partition plainCut held = .ok (l,r) ∧ Scheduler.rejoin plainCut l r = .ok lr ∧ tailGrants tail l lr = held := by
  let l : Standard.Local := (([],{held.1.2 with owned := {}}),none,none)
  refine ⟨l,held,held,?_,?_,?_⟩
  all_goals obtain ⟨⟨xs,⟨⟨tx,rx⟩,last,status⟩⟩,channel,txn⟩ := held
  · simp [l,Scheduler.partition,plainCut,noGrants,Standard.runtime,Vive.Link.runtime,LinkProgram.runtime,
      Vive.Frame.runtime,System.runtime,System.divide,Channel.runtime,Runtime.Service.Grants.initial,
      Channel.Rights.left,Channel.Rights.right]
    rfl
  · rfl
  · cases tail <;> rfl

theorem Access.expand {a : Context} (witness : Access p a.proc pc name xs op)
    (pc_ : a.proc.code[pc]? = some (.step (.call name ts xs []) y n))
    (size : slots.size = a.proc.decl.slots.length) (op_ : runOp policy slots w.memory op = .ok e) :
    Burst p cfg policy i 3 (.active (atFrame a pc slots held rows)) w
      (.active (atFrame a (if e.ok then y else n) e.slots held rows)) {w with memory := e.mem} := by
  let proc := witness.proc
  let start := entrySlots proc (Banks.actuals slots xs)
  have mirror : Transport.Mirrors xs slots start := Transport.entry slots xs proc
  obtain ⟨v,exec,out⟩ := InlineAccess.apply mirror witness.mapped (size.symm ▸ witness.publication) op_
  let tail := a.proc.decl.body[pc]!.tailCall
  obtain ⟨left,right,both,ready,restore,final_⟩ := cycle held tail
  let worker := a.call proc pc slots xs y n plainCut right rows tail
  let inside := Banks.child rows xs
  let dst := if v.ok then witness.yes else witness.no
  have entry_ : Banks.tick p cfg policy i (state a pc slots held rows w) = state worker 0 start left inside w := by
    rw [Banks.call_tick pc_ witness.found witness.local_]
    simp only [witness.vacant,empty,witness.plain,ready,Except.toOption,Option.bind]
    rfl
  have next : Banks.tick p cfg policy i (state worker 0 start left inside w) =
      state worker dst v.slots left inside {w with memory := v.mem} := by
    have pos : worker.proc.code[0]? = some (.step (InlineAccess.operation witness.action) witness.yes witness.no) := witness.site
    rw [Banks.plain_tick pos (scalar _),exec]
    simp only [Except.toOption,Option.bind,retains]
    rfl
  have exit : proc.code[dst]? = some (.ret v.ok) := by
    unfold dst
    cases v.ok
    · exact witness.failure
    · exact witness.success
  have last : Banks.tick p cfg policy i (state worker dst v.slots left inside {w with memory := v.mem}) =
      state a (if e.ok then y else n) e.slots held rows {w with memory := e.mem} := by
    unfold worker
    rw [Banks.resume_tick exit,restore]
    simp only [Except.toOption,Option.bind,inside,recovered,final_,Banks.returned,out.slots,out.exit,out.memory]
  exact .next (tick entry_) rfl (.next (tick next) rfl (.one (tick last)))

end Vive.Compiler.Optimization.Scheduled.Replay
