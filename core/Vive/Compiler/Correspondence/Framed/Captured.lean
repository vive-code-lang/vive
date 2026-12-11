-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.ReturnSyntax
import Vive.Compiler.Correspondence.Framed.CallLocations
import Vive.Compiler.Correspondence.Frame.Availability

/-! Follow one operand of a written return tuple through evaluation
    and publication to its named result on the selected exit. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Core.Reference
open Frame (Lifetime)
open Frame.Lifetime (Mode)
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

private def bind (scope actual : Check.OperandScope) (staged : List String)
    (pc : String → Result Nat) (x : ReturnedPlace) : Result Capture := do
  let offset := (staged.findIdx? (· == x.destination)).elim 0 (staged.length - ·)
  return ⟨← readOperand scope x.place,← readOperand scope x.saved,← actual.index x.destination,
          ← scope.index x.destination,offset,← pc x.readAt,← pc x.commitAt⟩

def resolve (s : Frame.Script) (x : ReturnedPlace) : Result Capture :=
  bind (Check.OperandScope.ofProc (ValueInputs.bodyScope s.frame)) (Check.OperandScope.ofProc s.frame)
    s.frame.stagedResults (lookup s) x

/-- All return sites use the same source labels and the two layouts of
    a staged result, inside the body and at the public boundary. -/
structure Checks (p : Frame.Order.Program) (q : CheckedProc) extends Lifetime.Checks p q where
  pc : {f // f = lookup p.script}
  capture : {f // f = resolve p.script}

def Checks.prepare (p : Frame.Order.Program) (q : CheckedProc) : Checks p q :=
  let d := p.script.frame
  let labels := deferredIndex fun _ => Analysis.Associations.ofList d.labels
  let pc := fun key => marker key (labels.get.lookup key)
  let capture := bind (Check.OperandScope.ofProc (ValueInputs.bodyScope d)) (Check.OperandScope.ofProc d)
    d.stagedResults pc
  ⟨.prepare p q,⟨pc,rfl⟩,⟨capture,rfl⟩⟩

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

abbrev Valid (c : Capture) (p : Frame.Order.Program) (q : CheckedProc) (last : Nat) (mode := Mode.value) :=
  c.evaluated.Available p q mode ∧ (c.published last).Available p q ∧ (c.outward last).Available p q

def Checked (s : Frame.Order.Program) (q : CheckedProc) (ok : Bool) (last : Nat) (x : ReturnedPlace) : Prop :=
  ∃ c, resolve s.script x = .ok c ∧ named q ok x.destination c.destination ∧ c.Valid s q last

def certify (s : Frame.Order.Program) (q : CheckedProc) (ok : Bool) (last : Nat) (x : ReturnedPlace)
    (checks : Checks s q := .prepare s q) : Result (PLift (Checked s q ok last x)) := do
  letI (r : Lifetime) : Decidable (r.Available s q) := checks.available r
  match found : checks.capture.val x with
  | .error e => throw e
  | .ok c =>
    if h : named q ok x.destination c.destination then
      if a : c.evaluated.Available s q then
        if b : (c.published last).Available s q ∧ (c.outward last).Available s q then
          return ⟨⟨c,by rwa [checks.capture.property] at found,h,a,b⟩⟩
        else throw s!"publication of '{x.destination}' is not preserved to return"
      else throw s!"operand of '{x.destination}' may change before publication"
    else throw s!"'{x.destination}' is not a named output"

open Frame.Order (Checkpoint Edge Visit Points emitted)
open Frame.Lifetime (content)

def time (c : Capture) (commit : Bool) := if commit then c.commitAt else c.readAt
def source (c : Capture) (commit : Bool) := if commit then c.held else c.value

def written (c : Capture) (last : Nat) := (c.published last).point.join (c.outward last).point

def mark (c : Capture) (last : Nat) (commit : Bool) (mode := Mode.value) :=
  let finish := c.written last
  if commit then finish else (c.evaluated.point mode).join finish

variable {initial out : Slots} {c : Capture} {p : Frame.Order.Program} {q : CheckedProc}

private theorem Valid.boundary (v : c.Valid p q last mode) :
    (c.published last).point.value (last-c.offset) = (c.outward last).point.value (last-c.offset) :=
  v.2.1.atLast.trans ((c.outward last).atFirst).symm

private theorem Valid.published (v : c.Valid p q last mode) :
    (c.written last).Valid q.decl.slots.length (Edge p.graph q.decl p.read (emitted p q) policy) := by
  exact Checkpoint.Valid.join (v.2.1.point (policy := policy)) v.2.2.point v.2.1.le rfl v.2.2.le v.boundary

private theorem Valid.written (v : c.Valid p q last mode) :
    (c.written last).value c.commitAt = fun s => content s c.held :=
  ((c.published last).point.join_left (c.outward last).point v.2.1.le).trans (c.published last).atFirst

private theorem Valid.outward (v : c.Valid p q last mode) :
    (c.written last).value last = fun s => liveAt s c.destination :=
  ((c.published last).point.join_right (c.outward last).point v.boundary v.2.2.le).trans v.2.2.atLast

private theorem Valid.until (v : c.Valid p q last mode) : c.commitAt ≤ last :=
  Nat.le_trans v.2.1.le v.2.2.le

private theorem Valid.mid (v : c.Valid p q last mode) :
    (c.evaluated.point mode).value c.commitAt = (c.written last).value c.commitAt :=
  v.1.atLast.trans v.written.symm

theorem Valid.marked (v : c.Valid p q last mode) (commit : Bool) :
    (c.mark last commit mode).Valid q.decl.slots.length (Edge p.graph q.decl p.read (emitted p q) policy) := by
  cases commit
  · exact Checkpoint.Valid.join (v.1.point (policy := policy)) v.published v.1.le rfl v.until v.mid
  · exact v.published

theorem first (c : Capture) (last : Nat) (commit : Bool) (mode := Mode.value) :
    (c.mark last commit mode).first = c.time commit := by cases commit <;> rfl

theorem Valid.ends (v : c.Valid p q last mode) (commit : Bool) : (c.mark last commit mode).live last := by
  cases commit
  · exact ⟨Nat.le_trans v.1.le v.until, Nat.le_refl _⟩
  · exact ⟨v.until,Nat.le_refl _⟩

private theorem Valid.startValue (v : c.Valid p q last mode) (commit : Bool) :
    (c.mark last commit mode).value (c.time commit) = fun s => (if commit then Mode.value else mode).load s (c.source commit) := by
  cases commit
  · exact ((c.evaluated.point mode).join_left (c.written last) v.1.le).trans (c.evaluated.loadFirst mode)
  · exact v.written

private theorem Valid.endValue (v : c.Valid p q last mode) (commit : Bool) :
    (c.mark last commit mode).value last = fun s => liveAt s c.destination := by
  cases commit
  · exact ((c.evaluated.point mode).join_right (c.written last) v.mid v.until).trans v.outward
  · exact v.outward

def Recorded (p : Frame.Order.Program) (q : CheckedProc) (policy : RunPolicy) (initial out : Slots)
    (events : List Frame.Order.Event) (seen : Nat → Visit) (c : Capture) (commit : Bool) (load := Mode.value) :=
  let state := seen (c.time commit)
  Projected p q policy initial (c.time commit) state.slots state.events ∧ state.events <+: events ∧
    liveAt out c.destination = load.load state.slots (c.source commit)

abbrev Record (p : Frame.Order.Program) (q : CheckedProc) (policy : RunPolicy) (initial out : Slots)
    (events : List Frame.Order.Event) (last : Nat) (seen : Nat → Visit) :=
  Points (fun m => m.Valid q.decl.slots.length (Edge p.graph q.decl p.read (emitted p q) policy))
    (Projected p q policy initial) last ⟨out,events⟩ seen

theorem Valid.observed (v : c.Valid p q last mode) (visit : Record p q policy initial out events last seen)
    (commit : Bool) : Recorded p q policy initial out events seen c commit (if commit then .value else mode) := by
  have h := visit.at_ (c.mark last commit mode) (v.marked commit) (v.ends commit)
  unfold Frame.Order.Observed at h
  rw [first _ _ _ mode,v.startValue,v.endValue] at h
  exact h

theorem Valid.initialized (v : c.Valid p q last mode) (size : initial.size = q.decl.slots.length)
    (visit : Record p q policy initial out events last seen) :
    mode.Initialized (seen c.readAt).slots c.value := by
  intro kind path eq
  subst mode
  obtain ⟨at_,_,same⟩ := v.observed visit true
  obtain ⟨_,_,lexical⟩ := v.observed visit false
  have active : c.evaluated.during c.commitAt := by
    rcases v.1 with empty|⟨h,_⟩
    · exact empty.2.elim
    · exact ⟨h.1,Nat.le_refl _⟩
  obtain ⟨x,get⟩ := v.1.issues size at_ active
  exact ⟨x,lexical.symm.trans (same.trans get)⟩

theorem Valid.record (v : c.Valid p q last) (visit : Record p q policy initial out events last seen)
    (commit : Bool) : Recorded p q policy initial out events seen c commit := by
  simpa using v.observed visit commit

theorem Valid.ordered {d : Capture} (a : c.Valid p q last left) (b : d.Valid p q last right)
    (visit : Record p q policy initial out events last seen) (le : c.time u ≤ d.time v) :
    (seen (c.time u)).events <+: (seen (d.time v)).events := by
  rw [←first c last _ left,←first d last _ right] at le ⊢
  exact visit.ordered _ _ (a.marked u) (b.marked v) (a.ends u) (b.ends v) le

end Capture
end Vive.Compiler.Correspondence.Framed
