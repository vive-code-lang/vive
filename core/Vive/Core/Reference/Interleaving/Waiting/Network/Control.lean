-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Tree
import Vive.Core.Reference.Interleaving.Waiting.Network.Signals

/-! Project each activation onto the procedure and program counter, the
    publication reader and its parked calls. A suspended fork records
    all four return continuations so each pair of exits resumes the
    same instruction as in the Reference scheduler. -/
namespace Vive.Core.Reference.Interleaving.Waiting.Network
open Scheduler (Task Activation Saved)
open Authority (Ready Plan action)

structure Return where
  name : String
  yes : Nat
  no : Nat
  cut : Cut
  reader : Reader
  deriving DecidableEq, Hashable

abbrev Stack := List Return

structure Targets where
  both : Nat
  left : Nat
  right : Nat
  neither : Nat
  deriving DecidableEq, Hashable

def targets (s : Parallel.Site) : Targets := ⟨s.both,s.leftOnly,s.rightOnly,s.neither⟩

def Targets.pc (d : Targets) (l r : Bool) :=
  if l then (if r then d.both else d.left) else (if r then d.right else d.neither)

inductive Cursor where
  | run (name : String) (pc : Nat) (reader : Reader) (stack : Stack)
  | join (name : String) (then_ : Targets) (stack : Stack) (cut : Cut) (left right : Cursor)
  | done (tag : Bool) (reader : Reader)
  | fault
  deriving DecidableEq, Hashable

def stack : List Machine.Continuation → List Saved → Stack
  | k::ks,s::ss => ⟨k.caller.proc.decl.name,k.yes,k.no,s.cut.2.1,s.held.2.1⟩ :: stack ks ss
  | _,_ => []

def cursor : Task → Cursor
  | .active a => .run a.frame.proc.decl.name a.frame.pc a.held.2.1 (stack a.stack a.saved)
  | .joining a site cut l r =>
    .join a.frame.proc.decl.name (targets site) (stack a.stack a.saved) cut.2.1 (cursor l) (cursor r)
  | .returned (.returned tag _) held _ => .done tag held.2.1
  | .returned (.fault _) .. => .fault

abbrev State := Cursor × Signals

def state (t : Task) (w : Scheduler.World) : State := (cursor t,signals w.protocols)

def bodies (p : Checked) (name : String) : List CheckedProc :=
  p.procs.filter (fun q => q.decl.name == name)

def sides (l r : Cursor) : Branch :=
  match l,r with
  | .fault, _ | _, .fault | .done .., .done .. => .finish
  | .done .., _ => .right
  | _, .done .. => .left
  | _,_ => .both

theorem sides_cursor (l r : Task) : sides (cursor l) (cursor r) = branches l r := by
  cases l
  case' returned stop held banks => cases stop
  all_goals
    cases r
    case' returned s held banks => cases s
  all_goals rfl

def stops (p : Checked) (s : Signals) (empty_ : Bool) : Cursor → Bool
  | .fault | .done .. => false
  | .run name pc r _ => (bodies p name).any fun q => match q.code[pc]? with
      | some (.step (.protocol op) ..) => wait op r s empty_
      | _ => false
  | .join _ _ _ _ l r => (sides l r).stalled (stops p s empty_ l) (stops p s empty_ r)

variable {p : Checked} {plan : Plan p} {id : Nat}

theorem listed {q : CheckedProc} (member : q ∈ p.procs) : q ∈ bodies p q.decl.name :=
  List.mem_filter.mpr ⟨member,beq_self_eq_true _⟩

private theorem propagate (b : Branch) (left : l = true → a = true) (right : r = true → z = true) :
    b.stalled l r → b.stalled a z := by
  cases b <;> simp only [Branch.stalled,Bool.and_eq_true]
  · exact fun h => h
  · exact left
  · exact right
  · exact fun h => ⟨left h.1,right h.2⟩

theorem mayStop (ready : Ready plan id g d q task) (stuck : stalled cfg g task) :
    stops p (signals g) g.1.2.pending.isEmpty (cursor task) := by
  induction ready with
  | active ks point =>
    obtain ⟨_,_,_,_,ins,read,held⟩ := action_wait stuck
    apply List.any_eq_true.mpr
    refine ⟨_,listed point.member,?_⟩
    simp only [ins]
    exact waits read held
  | done | fault => contradiction
  | joining member ks fam join l r il ir =>
    simp only [stops,cursor,sides_cursor]
    exact propagate _ il ir stuck

end Vive.Core.Reference.Interleaving.Waiting.Network
