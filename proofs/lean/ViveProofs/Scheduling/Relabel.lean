-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Relabel.Projection
import Vive.Core.Reference.InstructionStep
import Vive.Compiler.Correspondence.Scheduling.Routing

namespace ViveProofs.Scheduling
open Vive.Core Reference

open Machine (Frame Continuation Next)
open Scheduler (Activation Task)
open Vive.Compiler.Correspondence.Scheduling (Branch turn phase forms)

namespace Relabel
variable (b : Relabel) {a : Activation}

/-- Only the call at the current instruction can use the
    procedure lookup during a single machine step. -/
def Resolves (b : Relabel) (p other : Checked) : Option Instr → Prop
  | some (.step (.call name ..) ..) => Machine.findProc other name = (Machine.findProc p name).map b.proc
  | _ => True

theorem Resolves.of_call {site : Option Instr}
    (get : ∀ name ts args ws y n, site = some (.step (.call name ts args ws) y n) →
      Machine.findProc other name = (Machine.findProc p name).map b.proc) : b.Resolves p other site := by
  cases site <;> try exact True.intro
  rename_i ins
  cases ins <;> try exact True.intro
  case step op _ _ =>
    cases op <;> first | exact True.intro | exact get _ _ _ _ _ _ rfl

theorem machine (b : Relabel) {f : Frame} (hit : (b.proc f.proc).code[f.pc]? = f.proc.code[f.pc]?)
    (lookup : b.Resolves p other f.proc.code[f.pc]?) :
    Machine.advance other policy (b.frame f) (b.stack ks) mem =
      (Machine.advance p policy f ks mem).map b.next := by
  cases at_ : f.proc.code[f.pc]? with
  | none => simp only [Machine.advance,frame,hit,at_]; rfl
  | some instr =>
    cases instr with
    | fault =>
      simp [Machine.advance,frame,hit,at_,stack,caller,List.foldl_map,Except.map,next,nextWith,
        Machine.Frame.unwinding,Machine.Continuation.unwinding,CheckedProc.prioritiesAt,CheckedProc.priorityGroupsAt,b.header]
      rfl
    | ret ok => simp only [Machine.advance,frame,hit,at_]; cases ks <;> rfl
    | jump dst => simp only [Machine.advance,frame,hit,at_]; rfl
    | step op yes no =>
      rcases Machine.call_or_primitive op with ⟨name,types,args,windows,rfl⟩ | ordinary
      · have get : Machine.findProc other name = (Machine.findProc p name).map b.proc := by
          rw [at_] at lookup
          exact lookup
        simp only [Machine.advance,frame,hit,at_,get,bind,Except.bind]
        cases k : prepareCall f.slots args windows with
        | error => rfl
        | ok v =>
          cases v with
          | none => rfl
          | some pair_ =>
            obtain ⟨_,_⟩ := pair_
            cases found : Machine.findProc p name with
            | error => rfl
            | ok q =>
              simp [found,pure,Except.pure,Except.map,Machine.frame,next,nextWith,b.header]
              split <;> rfl
      · rw [Machine.advance_primitive (f := b.frame f) (hit.trans at_) ordinary,
          Machine.advance_primitive at_ ordinary,show (b.frame f).slots = f.slots from rfl]
        cases runOp policy f.slots mem op <;> rfl

theorem binds {r : Result α} {f : α → Result β} {g : α → Result γ} {k : β → γ}
    (h : ∀ v, g v = (f v).map k) : (r >>= g) = (r >>= f).map k := by
  cases r with
  | error => rfl
  | ok v => exact h v

theorem bank (ds : Relabel) : Scheduler.runBank cfg (ds.leaf a) w op y n =
    (Scheduler.runBank cfg a w op y n).map ds.pair := by
  simp only [Scheduler.runBank,leaf,frame,ds.header]
  split
  · rename_i ok rows _
    cases ok
    · rfl
    · simp only [↓reduceIte]
      cases op
      all_goals repeat' first | rfl | contradiction | split
  · rfl

theorem protocol (ds : Relabel) : Scheduler.runProtocol cfg (ds.leaf a) w op y n =
    (Scheduler.runProtocol cfg a w op y n).map ds.pair := by
  simp only [Scheduler.runProtocol,leaf,frame]
  split
  case' h_1 => apply binds; intro value
  all_goals
    simp only [pure_bind]
    split
    · rfl
    · rfl
    · rename_i ok next shared _
      cases ok
      · rfl
      · simp only [↓reduceIte]
        repeat' first | rfl | contradiction | split

@[simp] theorem phase_eq (t : Task) : phase (b.task t) = phase t := by cases t <;> rfl

def branch (c : Branch) : Branch :=
  ⟨b.leaf c.parent,restore b.name c.site,c.cut,c.side,b.task c.sibling⟩

theorem place (c : Branch) (t : Task) : b.task (c.place t) = (b.branch c).place (b.task t) := by
  obtain ⟨_,_,_,side,_⟩ := c
  cases side <;> rfl

theorem nest {c : Branch} (select_ : c.selected tick t)
    (one : Scheduler.visit action_ (tick/2) w (b.task t) = .ok (b.task u,v)) :
    Scheduler.visit action_ tick w (b.task (c.place t)) = .ok (b.task (c.place u),v) := by
  have picked : (b.branch c).selected tick (b.task t) := by
    simpa [branch,Branch.selected,turn] using select_
  rw [place,place,(b.branch c).visit picked,one]
  rfl

theorem direct (ready : ∀ side, turn tick l r ≠ .child side)
    (run : Scheduler.visit next₁ tick w (.joining a site c l r) = .ok (t,v)) :
    v = w ∧ Scheduler.visit next₂ tick z (b.task (.joining a site c l r)) = .ok (b.task t,z) := by
  induction l using forms <;> induction r using forms
  all_goals try exact (ready _ rfl).elim
  all_goals rw [Scheduler.visit.eq_def] at run
  all_goals first
    | (cases run; exact ⟨rfl,rfl⟩)
    | (obtain ⟨_,merge,done⟩ := Result.bind_ok run; cases done; simp only [task,Scheduler.visit,merge]; exact ⟨True.intro,rfl⟩)

end Relabel

end ViveProofs.Scheduling
