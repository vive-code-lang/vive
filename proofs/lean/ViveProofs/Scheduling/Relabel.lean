-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.InstructionStep
import Vive.Compiler.Correspondence.Scheduling.Routing

namespace ViveProofs.Scheduling
open Vive.Core Reference

open Machine (Frame Continuation Next)
open Scheduler (Activation Task)
open Vive.Compiler.Correspondence.Scheduling (Branch turn phase forms)

/-- Change program labels in an activation and its callers.
    Live slots, grants, bank numbers and reply data stay with
    their original owners. -/
structure Relabel where
  name : String → String
  proc : CheckedProc → CheckedProc
  header : ∀ q, (proc q).decl = {q.decl with name := name q.decl.name}

/-- A copied procedure has its own dispatch name. The projection
    retains the caller's positions and restores ordinary call targets. -/
def Copies.redirect (name : String → String) : IR.Instruction (Operation α β) → IR.Instruction (Operation α β)
  | .step (.call fn ts args ws) y n => .step (.call (name fn) ts args ws) y n
  | ins => ins

namespace Relabel
variable (b : Relabel) {a : Activation}

def restore (name : String → String) (s : Parallel.Site) : Parallel.Site :=
  {s with left := {s.left with name := name s.left.name}, right := {s.right with name := name s.right.name}}

@[simp] theorem slots : entrySlots (b.proc q) args = entrySlots q args := by
  simp [entrySlots,b.header q]

def frame (f : Frame) := {f with proc := b.proc f.proc}
def caller (k : Continuation) := {k with caller := b.frame k.caller}
def stack (ks : List Continuation) := ks.map b.caller
def next : Next → Next
  | .stop reason mem => .stop reason mem
  | .next f ks mem => .next (b.frame f) (b.stack ks) mem

def leaf (a : Activation) := {a with frame := b.frame a.frame,stack := b.stack a.stack}

def task : Task → Task
  | .active a => .active (b.leaf a)
  | .joining a site c l r => .joining (b.leaf a) (restore b.name site) c (task l) (task r)
  | .returned o hs bs => .returned o hs bs

def pair (v : Task × σ) := (b.task v.1,v.2)

@[simp] theorem stack_length (ks : List Continuation) : (b.stack ks).length = ks.length := by simp [stack]

theorem entry : Machine.frame (b.proc q) xs = b.frame (Machine.frame q xs) := by
  simp [Machine.frame,frame,b.slots]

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
      simp [Machine.advance,frame,hit,at_,stack,caller,List.foldl_map,Except.map,next,b.header]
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
              simp [found,pure,Except.pure,Except.map,Machine.frame,next,b.header]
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
      case cleanup => apply binds; intro value; rfl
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
