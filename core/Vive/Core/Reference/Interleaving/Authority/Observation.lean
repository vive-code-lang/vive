-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Protocol
import Vive.Core.Reference.Interleaving.Authority.Control

/-! A scheduler turn selects at most one active primitive. Reconstruct
    its command from the input slots and grants before that turn. Data
    instructions, service calls, provider replies and joins are silent
    with respect to the protocol stores. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

open Runtime.Service (RunOptions)

structure Action where
  op : Standard.Op
  held : Local
  event : Standard.Event

def Action.request (cmd : Action) : Option Request := Interface.Settlement.selected cmd.op cmd.event

def signal (mark : Option Action) := mark.bind Action.request

def action (cfg : RunOptions) (a : Activation) : Option Action :=
  match a.frame.proc.code[a.frame.pc]? with
  | some (.step (.protocol op) ..) =>
    (resolve a.frame.slots op).toOption.map fun cmd => ⟨cmd,a.held,event cfg⟩
  | _ => none

/-- Observe a turn using the same task-selection rule as Scheduler.visit.
    A ready join or propagating fault occupies one turn. -/
def selected (cfg : RunOptions) (tick : Nat) : Task → Option Action
  | .active a => action cfg a
  | .returned .. => none
  | .joining _ _ _ l r =>
    match l,r with
    | .returned (.fault _) .., _ | _, .returned (.fault _) ..
    | .returned (.returned ..) .., .returned (.returned ..) .. => none
    | _, _ =>
      let takeLeft := match l,r with
        | .returned .., _ => false
        | _, .returned .. => true
        | _, _ => tick % 2 == 0
      if takeLeft then selected cfg (tick/2) l else selected cfg (tick/2) r

inductive Seen : Option Action → Store → Store → Prop
  | silent : Seen none g g
  | wait (ran : runtime.prim op x g e = some .wait) : Seen (some ⟨op,x,e⟩) g g
  | next (ran : runtime.prim op x g e = some (.next b y h)) : Seen (some ⟨op,x,e⟩) g h

variable {id : Nat} {p : Checked} {plan : Plan p}

/-- One successful step carries its complete state invariant, a bound on
    sibling interference and the matching raw library operation. -/
structure Move (plan : Plan p) (id : Nat) (base : Territory) (root : CheckedProc)
    (mark : Option Action) (before : Store) (task : Task) (after : Store) (cursor : Cursor := none) : Prop where
  ready : Ready plan id after base root task (cursor.advance (signal mark))
  world : (model id).world after
  transition : Acts id base before after cursor (signal mark)
  seen : Seen mark before after

theorem Move.change (m : Move plan id base q mark g t h cursor) : (model id).acts base g h :=
  m.transition.1

def Steady (plan : Plan p) (id : Nat) (base : Territory) (root : CheckedProc)
    (before : Store) (task : Task) (after : Store) (cursor : Cursor := none) : Prop :=
  Ready plan id before base root task cursor ∧ before = after

theorem Steady.move (unchanged : Steady plan id base q g t h cursor) (world : (model id).world g) :
    Move plan id base q none g t h cursor := by
  obtain ⟨ready,rfl⟩ := unchanged
  exact ⟨by simpa [signal],world,.silent,.silent⟩

private theorem seen {a : Activation} (rows : a.held.1.1 = [])
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.protocol op) yes no))
    (ran : Scheduler.runProtocol cfg a w op.model yes no = .ok (task,v)) :
    Seen (action cfg a) w.protocols v.protocols := by
  obtain ⟨cmd,eff,read,move,effect⟩ := (protocol_iff rows).mp ran
  simp only [action,site,read,Except.toOption,Option.map_some]
  cases eff with
  | wait => cases effect; exact .wait move
  | next => cases effect; exact .next move

theorem Point.protocol {a : Activation} {w : World}
    (current : Point plan id w.protocols d a.frame.proc a.frame.pc a.held cursor)
    (stack : Stack plan id w.protocols base q d a.frame.proc a.stack a.saved cursor)
    (valid : (model id).world w.protocols)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.protocol op) yes no))
    (ran : Scheduler.runProtocol cfg a w op.model yes no = .ok (t,h)) :
    Move plan id base q (action cfg a) w.protocols t h.protocols cursor := by
  obtain ⟨_,held,arms,auth,positive,negative⟩ := current.read site
  have mark := seen held.rows site ran
  obtain ⟨cmd,_,read,_⟩ := (protocol_iff held.rows).mp ran
  have sig : signal (action cfg a) = input cfg op := by
    simp [signal,action,Action.request,site,read,Except.toOption,input_resolved read]
  cases protocol_step auth held valid ran with
  | wait quiet =>
    refine ⟨?_,valid,?_,mark⟩
    · rw [sig,quiet,Interface.Settlement.Cursor.silent]; exact .active stack current
    · rw [sig,quiet]; exact .silent
  | @next b s x g arm represented world change =>
    rw [← sig] at change represented
    obtain ⟨outer,act⟩ := stack.acted change
    have target : Typing.Arrives a.frame.proc (plan.atProc a.frame.proc) (if b then yes else no) s := by
      cases b
      · exact negative s (by simp [← show Language.pick arms false = arms.2 from rfl,arm])
      · exact positive s (by simp [← show Language.pick arms true = arms.1 from rfl,arm])
    exact ⟨.active outer (.at current.member target represented),world,act,mark⟩

end Vive.Core.Reference.Interleaving.Authority
