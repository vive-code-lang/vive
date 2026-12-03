-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.ReturnSyntax
import Vive.Compiler.Correspondence.Lifetimes

/-! Follow one operand of a written return tuple through evaluation
    and publication to its named result on the selected exit. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Core.Reference
open Frame (Lifetime)
open Frame.Order (Projected)

structure Capture where
  value : Arg
  held : Arg
  destination : Nat
  storage : Nat
  offset : Nat
  readAt : Nat
  commitAt : Nat

namespace Capture

def evaluated (c : Capture) : Lifetime := ⟨c.value,c.held,c.readAt,c.commitAt⟩
def published (c : Capture) (last : Nat) : Lifetime := ⟨c.held,.reg c.storage,c.commitAt,last-c.offset⟩
def outward (c : Capture) (last : Nat) : Lifetime := ⟨.reg c.storage,.reg c.destination,last-c.offset,last⟩

def lookup (s : Frame.Script) (key : String) : Result Nat :=
  (s.frame.labels.lookup key).elim (.error s!"missing result marker '{key}'") .ok

def operand (s : Frame.Script) (n : String) : Result Arg := do
  let scope := Check.OperandScope.ofProc (ValueInputs.bodyScope s.frame)
  if n.toNat?.isSome then return ← scope.word n
  return .reg (← scope.index n)

def resolve (s : Frame.Script) (x : ReturnedPlace) : Result Capture := do
  let scope := Check.OperandScope.ofProc (ValueInputs.bodyScope s.frame)
  let staged := s.frame.stagedResults
  let offset := (staged.findIdx? (· == x.destination)).elim 0 (staged.length - ·)
  let actual := Check.OperandScope.ofProc s.frame
  return ⟨← operand s x.place,← operand s x.saved,← actual.index x.destination,← scope.index x.destination,offset,
          ← lookup s x.readAt,← lookup s x.commitAt⟩

theorem resolve_source {s : Frame.Script} (got : resolve s x = .ok c) :
    operand s x.place = .ok c.value ∧ lookup s x.readAt = .ok c.readAt ∧ lookup s x.commitAt = .ok c.commitAt := by
  obtain ⟨_,start,r⟩ := Result.bind_ok got
  obtain ⟨_,_,r⟩ := Result.bind_ok r
  obtain ⟨_,_,r⟩ := Result.bind_ok r
  obtain ⟨_,_,r⟩ := Result.bind_ok r
  obtain ⟨_,first,r⟩ := Result.bind_ok r
  obtain ⟨_,next,eq⟩ := Result.bind_ok r
  cases eq
  exact ⟨start,first,next⟩

def named (q : CheckedProc) (ok : Bool) (key : String) (index : Nat) : Bool :=
  q.decl.args[index]?.any fun f => f.name == key && q.decl.liveOnExit ok f

theorem named_iff : named q ok key index = true ↔
    ∃ f, q.decl.args[index]? = some f ∧ f.name = key ∧ q.decl.liveOnExit ok f = true := by
  unfold named
  cases q.decl.args[index]? <;> simp

abbrev Valid (c : Capture) (p : Frame.Order.Program) (q : CheckedProc) (last : Nat) :=
  c.evaluated.Available p q ∧ (c.published last).Available p q ∧ (c.outward last).Available p q

def Checked (s : Frame.Order.Program) (q : CheckedProc) (ok : Bool) (last : Nat) (x : ReturnedPlace) : Prop :=
  ∃ c, resolve s.script x = .ok c ∧ named q ok x.destination c.destination ∧ c.Valid s q last

def certify (s : Frame.Order.Program) (q : CheckedProc) (ok : Bool) (last : Nat) (x : ReturnedPlace) :
    Result (PLift (Checked s q ok last x)) := do
  match found : resolve s.script x with
  | .error e => throw e
  | .ok c =>
    if h : named q ok x.destination c.destination then
      if a : c.evaluated.Available s q then
        if b : (c.published last).Available s q ∧ (c.outward last).Available s q then
          return ⟨⟨c,found,h,a,b⟩⟩
        else throw s!"publication of '{x.destination}' is not preserved to return"
      else throw s!"operand of '{x.destination}' may change before publication"
    else throw s!"'{x.destination}' is not a named output"

open Frame.Order (Checkpoint Edge Visit Points emitted)
open Frame.Lifetime (content)

def time (c : Capture) (commit : Bool) := if commit then c.commitAt else c.readAt
def source (c : Capture) (commit : Bool) := if commit then c.held else c.value

def written (c : Capture) (last : Nat) := (c.published last).point.join (c.outward last).point

def mark (c : Capture) (last : Nat) (commit : Bool) :=
  let finish := c.written last
  if commit then finish else c.evaluated.point.join finish

variable {initial out : Slots} {c : Capture} {p : Frame.Order.Program} {q : CheckedProc}

private theorem Valid.boundary (v : c.Valid p q last) :
    (c.published last).point.value (last-c.offset) = (c.outward last).point.value (last-c.offset) :=
  v.2.1.atLast.trans ((c.outward last).atFirst).symm

private theorem Valid.published (v : c.Valid p q last) :
    (c.written last).Valid q.decl.slots.length (Edge p.graph q.decl p.read (emitted p q) policy) := by
  exact Checkpoint.Valid.join (v.2.1.point (policy := policy)) v.2.2.point v.2.1.le rfl v.2.2.le v.boundary

private theorem Valid.written (v : c.Valid p q last) :
    (c.written last).value c.commitAt = fun s => content s c.held :=
  ((c.published last).point.join_left (c.outward last).point v.2.1.le).trans (c.published last).atFirst

private theorem Valid.outward (v : c.Valid p q last) :
    (c.written last).value last = fun s => liveAt s c.destination :=
  ((c.published last).point.join_right (c.outward last).point v.boundary v.2.2.le).trans v.2.2.atLast

private theorem Valid.until (v : c.Valid p q last) : c.commitAt ≤ last :=
  Nat.le_trans v.2.1.le v.2.2.le

private theorem Valid.mid (v : c.Valid p q last) :
    c.evaluated.point.value c.commitAt = (c.written last).value c.commitAt :=
  v.1.atLast.trans v.written.symm

theorem Valid.marked (v : c.Valid p q last) (commit : Bool) :
    (c.mark last commit).Valid q.decl.slots.length (Edge p.graph q.decl p.read (emitted p q) policy) := by
  cases commit
  · exact Checkpoint.Valid.join (v.1.point (policy := policy)) v.published v.1.le rfl v.until v.mid
  · exact v.published

theorem first (c : Capture) (last : Nat) (commit : Bool) :
    (c.mark last commit).first = c.time commit := by cases commit <;> rfl

theorem Valid.ends (v : c.Valid p q last) (commit : Bool) : (c.mark last commit).live last := by
  cases commit
  · exact ⟨Nat.le_trans v.1.le v.until, Nat.le_refl _⟩
  · exact ⟨v.until,Nat.le_refl _⟩

private theorem Valid.startValue (v : c.Valid p q last) (commit : Bool) :
    (c.mark last commit).value (c.time commit) = fun s => content s (c.source commit) := by
  cases commit
  · exact (c.evaluated.point.join_left (c.written last) v.1.le).trans c.evaluated.atFirst
  · exact v.written

private theorem Valid.endValue (v : c.Valid p q last) (commit : Bool) :
    (c.mark last commit).value last = fun s => liveAt s c.destination := by
  cases commit
  · exact (c.evaluated.point.join_right (c.written last) v.mid v.until).trans v.outward
  · exact v.outward

def Recorded (p : Frame.Order.Program) (q : CheckedProc) (policy : RunPolicy) (initial out : Slots)
    (events : List Frame.Order.Event) (seen : Nat → Visit) (c : Capture) (commit : Bool) :=
  let state := seen (c.time commit)
  Projected p q policy initial (c.time commit) state.slots state.events ∧ state.events <+: events ∧
    liveAt out c.destination = content state.slots (c.source commit)

abbrev Record (p : Frame.Order.Program) (q : CheckedProc) (policy : RunPolicy) (initial out : Slots)
    (events : List Frame.Order.Event) (last : Nat) (seen : Nat → Visit) :=
  Points (fun m => m.Valid q.decl.slots.length (Edge p.graph q.decl p.read (emitted p q) policy))
    (Projected p q policy initial) last ⟨out,events⟩ seen

theorem Valid.record (v : c.Valid p q last) (visit : Record p q policy initial out events last seen)
    (commit : Bool) : Recorded p q policy initial out events seen c commit := by
  have h := visit.at_ (c.mark last commit) (v.marked commit) (v.ends commit)
  unfold Frame.Order.Observed at h
  rw [first,v.startValue,v.endValue] at h
  exact h

theorem Valid.ordered {d : Capture} (a : c.Valid p q last) (b : d.Valid p q last)
    (visit : Record p q policy initial out events last seen) (le : c.time u ≤ d.time v) :
    (seen (c.time u)).events <+: (seen (d.time v)).events := by
  rw [←first c last,←first d last] at le ⊢
  exact visit.ordered _ _ (a.marked u) (b.marked v) (a.ends u) (b.ends v) le

end Capture
end Vive.Compiler.Correspondence.Framed
