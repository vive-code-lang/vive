-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Edit.Actions
import Vive.Core.Reference.Library.Adapter.Landing

/-! The prelude and a trial lap suggest which slots stay fixed.
    Carry the other slots forward. Check the full lap, the middle
    element and the exit against this invariant. -/
namespace Vive.Core.Reference.Library.Bytes.Edit.Loop
open Adapter

def enter (q : Query) (r : Request) (saved : Slots) : Point q .enter := ⟨r,r.m,0,saved,rfl⟩
def stable : Symbol Key Unit → Bool
  | .word (.ref .given) | .word (.ref .size) | .word (.lit _) | .object _ | .vacant | .saved _ => true
  | _ => false

private theorem kept (d : Point q t) (saved : Slots) (h : stable v) :
    ((world d).withSaved saved).value v = (world (enter q d.r saved)).value v := by
  cases v with
  | vacant | saved _ | object _ => rfl
  | word v => cases v with
    | lit _ => rfl
    | ref k => cases k <;> first | rfl | contradiction

structure Layout where
  pc : Nat
  low : Nat
  high : Nat
  base : Frame
  stable : ∀ v ∈ base.toList, stable v

namespace Layout
variable (l : Layout)
def state (a b : Num) := (l.base.set! l.low (.word a)).set! l.high (.word b)
def first := l.state (.lit 0) (.ref .size)
def current (q : Query) := l.state (.ref .low) (.ref (limit q))
def next (q : Query) (t : Turn) := l.state (.ref (.plus (Reverse.width t.packed))) (.ref (if q=.fill then .size else .last))

def active (q : Query) (r : Request) (i : Nat) (saved : Slots) :=
  let s := (world (enter q r saved)).slots l.base
  (s.set! l.low (word i.toUInt64)).set! l.high (word (if q=.fill then r.v.length else r.v.length-i).toUInt64)

theorem fields (d : Point q t) (saved : Slots) :
    ((world d).withSaved saved).slots l.base = (world (enter q d.r saved)).slots l.base := by
  apply Array.toList_inj.mp
  simp only [Env.slots,Array.toList_map]
  exact List.map_congr_left fun v h => kept d saved (l.stable v h)

theorem entry (q) (r : Request) (saved : Slots) :
    ((world (enter q r #[])).withSaved saved).slots l.first = l.active q r 0 saved := by
  rw [first,state,Env.put,Env.put,fields]
  cases q <;> rfl

theorem atIndex (d : Point q t) : (world d).slots (l.current q) = l.active q d.r d.i d.saved := by
  change ((world d).withSaved d.saved).slots _ = _
  rw [current,state,Env.put,Env.put,fields]
  cases q <;> rfl

theorem advance (d : Point q t) (saved : Slots) :
    ((world d).withSaved saved).slots (l.next q t) = l.active q d.r (d.i+Reverse.width t.packed) saved := by
  rw [next,state,Env.put,Env.put,fields]
  cases q
  · rfl
  · have eq : Reverse.right d.r.v t.packed d.i = d.r.v.length - (d.i+Reverse.width t.packed) := by unfold Reverse.right;omega
    unfold active;rw [←eq];rfl

end Layout

def work (proc : CheckedProc) (l : Layout) (q : Query) (r : Request) (i : Nat) (saved : Slots) : Machine.Frame :=
  ⟨proc,l.pc,l.active q r i saved⟩

def lap (p : Checked) (proc : CheckedProc) (q : Query) (l : Layout) (t : Turn) (_ fuel : Nat) :=
  ∀ d : Point q t, ∃ saved, Leads p d.r.policy fuel
    (work proc l q d.r d.i d.saved) d.m (work proc l q d.r (d.i+Reverse.width t.packed) saved) (d.memory (t.writes q))

def lap? (p : Checked) (proc : CheckedProc) (q : Query) (l : Layout) (t : Turn) :
    Option (Plan (lap p proc q l t)) := do
  let step ← (reader p q t).segment? proc l.pc l.pc (l.current q) (again:=true)
  let f ← step.land? (l.next q t) (t.writes q)
  return ⟨f.cost,fun _ n budget d => by
    obtain ⟨saved,go⟩ := f.reaches d
    simp only [site,Layout.atIndex,Layout.advance] at go
    change Leads p d.r.policy f.cost.fixed _ _ _ _ at go
    have le : f.cost.fixed ≤ n := Nat.le_trans (Nat.le_add_right ..) budget
    exact ⟨saved,fun rest => (go rest).extend (Nat.add_le_add_right le _)⟩⟩

structure Reply (q : Query) where
  fields : Frame
  slots : Request → Slots
  meaning : ∀ d : Point q .stop, (world d).slots fields = slots d.r

private abbrev Exit (p : Checked) (proc : CheckedProc) (q : Query) (l : Layout) (reply : Reply q) :=
  Completion (world (q:=q) (t:=.stop)) p (site world proc l.pc (l.current q)) 0 true reply.fields 0
private theorem done (stop : Exit p proc q l reply) (s : stage q r m (units q r.v)) (saved : Slots) :
    Returns p r.policy stop.cost.fixed (work proc l q r (units q r.v) saved) m true (reply.slots r) (final q r) := by
  let d : Point q .stop := ⟨r,m,units q r.v,saved,rfl⟩
  have ran := stop.runs d
  simp only [site,Layout.atIndex,reply.meaning] at ran
  rw [←finish s]
  exact ran

private theorem loop (stop : Exit p proc q l reply) (each : ∀ b, lap p proc q l (.lap b) 0 rate)
    (s : stage q r m i) (saved : Slots) (end_ : i+n=units q r.v) :
    Returns p r.policy (rate*n+stop.cost.fixed) (work proc l q r i saved) m true (reply.slots r) (final q r) := by
  induction n generalizing i m saved with
  | zero =>
    simp only [Nat.add_zero] at end_
    subst i
    simpa only [Nat.mul_zero,Nat.zero_add] using done stop s saved
  | succ n ih =>
    let b := decide (i<Reverse.mirror r.v i)
    let d : Point q (.lap b) := ⟨r,m,i,saved,by exact ⟨by omega,fun _ => rfl⟩⟩
    obtain ⟨next,go⟩ := each b d
    have h := ih (d.next s) next (show i+1+n=units q r.v by omega)
    rw [Nat.mul_succ,Nat.add_comm (rate*n),Nat.add_assoc]
    exact go h

def layout (pc low high : Nat) (before : Frame) (trials : List Frame) : Layout :=
  let base := before.mapIdx fun i v => if stable v && trials.all (fun row => row[i]? = some v) then v else .saved i
  ⟨pc,low,high,base,fun v h => by
    obtain ⟨i,hi,rfl⟩ := Array.mem_mapIdx.mp (Array.mem_toList.mp h)
    split
    · rename_i valid
      simp only [Bool.and_eq_true] at valid
      exact valid.1
    · rfl⟩

structure Sweep (p : Checked) (proc : CheckedProc) (q : Query) (pc : Nat) (reply : Reply q) where
  initial : Frame
  cost : Cost
  runs : ∀ r saved, Returns p r.policy (cost.bound (units q r.v))
    ⟨proc,pc,((world (enter q r #[])).withSaved saved).slots initial⟩ r.m true (reply.slots r) (final q r)

def sweep? (p : Checked) (proc : CheckedProc) (q : Query) (pc low high : Nat) (before : Frame) (reply : Reply q) :
    Option (Sweep p proc q pc reply) := do
  let state := (before.set! low (num .low)).set! high (num (limit q))
  let trial ← (reader p q (.lap true)).segment? proc pc pc state (again:=true)
  let l := layout pc low high before [trial.out]
  let out ← (reader p q .stop).from? proc l.pc (l.current q) 0
  let stop ← out.finish? true reply.fields
  let visits ← Plan.partition [false,true] (by decide) (fun b => lap? p proc q l (.lap b))
  return ⟨l.first,⟨stop.cost.fixed,visits.cost.fixed⟩,fun r saved => by
    have each := visits.proves 0 visits.cost.fixed (Nat.le_refl _)
    have run := loop (reply:=reply) stop each (start q r) saved (Nat.zero_add _)
    simp only [Layout.entry,Cost.bound]
    rw [Nat.add_comm]
    exact run⟩

private def check (p : Checked) (proc : CheckedProc) (q : Query) (pc low high : Nat) :
    Option (Implementation (spec q) p proc) := do
  let pre ← (reader p q .enter).prelude? proc pc (frame q .vacant)
  let reply : Reply q := ⟨frame q (num .size),output q,fun _ => by cases q <;> rfl⟩
  let plan ← sweep? p proc q pc low high pre.out reply
  let begin ← pre.land? plan.initial
  return ⟨⟨begin.cost.fixed+plan.cost.fixed,plan.cost.rate⟩,fun r => by
    let d := enter q r #[]
    obtain ⟨saved,go⟩ := begin.reaches d
    have input : (world d).slots (frame q .vacant) = args q r := by cases q <;> rfl
    simp only [Adapter.entry,input] at go
    simp only [Call.runs,spec,Cost.bound,Nat.add_assoc]
    exact go (plan.runs r saved)⟩

def iterators : Instr → Option (Nat × Nat)
  | .step (.cmp .lt (.reg i) (.reg j)) .. | .step (.cmp .le (.reg j) (.reg i)) .. => some (i,j)
  | .step (.scalar _ (.integer ⟨.lt,_,_⟩ (.reg i) (.reg j))) ..
  | .step (.scalar _ (.integer ⟨.le,_,_⟩ (.reg j) (.reg i))) .. => some (i,j)
  | _ => none

def kernel? (p : Checked) (proc : CheckedProc) (q : Query) : Option (Implementation (spec q) p proc) := do
  for pc in [:proc.code.size] do
    if let some (lo,hi) := iterators proc.code[pc]! then
      if let some c := check p proc q pc lo hi then return c
  none
end Vive.Core.Reference.Library.Bytes.Edit.Loop
