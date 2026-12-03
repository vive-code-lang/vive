-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Model

/-! The scheduler implements register-backed channel sends and receives
    by staging a temporary word. Resolve the word before applying the
    protocol law and observe the same payload at the real destination. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

open Runtime.Service (RunOptions)

def event (cfg : RunOptions) : Standard.Event :=
  ((cfg.allocation,cfg.channelIO),1,⟨some ⟨cfg.deliver,cfg.ack⟩,cfg.cancel⟩)

/-- Resolve the one register operand needed before calling a protocol. -/
def resolve (slots : Slots) : Vive.Std.Operation → Result Standard.Op
  | .sendWord block i => return .inl (.channel (.send block (.word (← readArg slots (.reg i)))))
  | .recvWord block _ => return .inl (.channel (.recv block .word))
  | op => return op.model

def operands (slots : Slots) (op : Vive.Std.Operation) : Prop :=
  ∀ b i, op = .sendWord b i → (readArg slots (.reg i)).isOk

theorem resolve_iff : (resolve slots op).isOk ↔ operands slots op := by
  cases op <;> simp [resolve, operands, pure, Except.pure, Except.isOk, Except.toBool]
  rename_i b i
  cases readArg slots (.reg i) <;> rfl

theorem rule_matches (read : resolve slots op = .ok resolved) (t : Ctx) :
    Standard.rules.prim resolved t = Standard.rules.prim (Typing.authority op) t := by
  cases op <;> try {cases read; rfl}
  obtain ⟨v,_,done⟩ := Result.bind_ok read
  cases done
  obtain ⟨⟨_,_⟩,_,_⟩ := t
  rfl

private def strip (x : Local) : Local := (([],x.1.2),x.2)

def written (op : Vive.Std.Operation) (slots : Slots) (ok : Bool) (ch : Channel.Local) : Slots :=
  match op, ok, ch.last with
  | .recvWord _ i, true, some (.word n) => slots.set! i (some (.word n))
  | _, _, _ => slots

def resume (a : Activation) (op : Vive.Std.Operation) (yes no : Nat) (ok : Bool) (held : Local) : Activation :=
  let frame := {a.frame with slots := written op a.frame.slots ok held.1.2, pc := if ok then yes else no}
  {a with frame, held}

def response (a : Activation) (w : World) (op : Vive.Std.Operation) (yes no : Nat) :
    Language.Effect Local Store → Task × World
  | .wait => (.active a,w)
  | .next ok held protocols =>
    (.active (resume a op yes no ok (strip held)), {w with protocols})

private theorem protocol_dispatch (op : Vive.Std.Operation) :
    (Scheduler.runProtocol cfg a w op.model yes no).toOption =
      ((resolve a.frame.slots op).toOption.bind fun cmd =>
        runtime.prim cmd (strip a.held) w.protocols (event cfg)).map (response a w op yes no) := by
  cases op
  case sendWord b i =>
    cases read : readArg a.frame.slots (.reg i) <;> simp only [Scheduler.runProtocol,
      Vive.Std.ProtocolOp.model, resolve, read, pure, Except.pure, bind, Except.bind]
    · rfl
    · rename_i v
      cases raw : Channel.raw 1 (.send b (.word v)) a.held.1.2 w.protocols.1.2 cfg.channelIO <;>
        simp [runtime, Standard.runtime, LinkProgram.runtime, Link.runtime, Channel.runtime,
          Except.toOption, event, strip, System.getWord?, raw]
      rename_i eff
      cases eff <;> rfl
  case recvWord b i =>
    cases raw : Channel.raw 1 (.recv b .word) a.held.1.2 w.protocols.1.2 cfg.channelIO <;>
      simp only [Scheduler.runProtocol, Vive.Std.ProtocolOp.model, resolve, strip, event,
        pure, Except.pure, Except.toOption, bind, Except.bind, Option.bind, runtime, Standard.runtime,
        LinkProgram.runtime, Link.runtime, Channel.runtime, raw]
    · rfl
    · rename_i eff
      cases eff with
      | wait => rfl
      | next outcome localState shared =>
        cases outcome
        · rfl
        obtain ⟨v, got⟩ := Channel.recv_word raw
        cases localState
        cases got
        rfl
  all_goals
    simp only [Scheduler.runProtocol, Vive.Std.ProtocolOp.model, resolve, strip, event,
      pure, Except.pure, Except.toOption, bind, Except.bind, Option.bind]
    generalize raw : runtime.prim _ _ _ _ = result
    cases result with
    | none => rfl
    | some eff => cases eff <;> rfl

private theorem strip_eq {x : Local} (h : x.1.1 = []) : strip x = x := by
  rcases x with ⟨⟨_,_⟩,_⟩
  cases h
  rfl

private theorem optional {r : Result α} {x : α} : r.toOption = some x ↔ r = .ok x := by
  cases r <;> simp [Except.toOption]

/-- Exact execution of a word-backed or literal protocol instruction, from
    the operands in the data frame and the grant state held by the task. -/
theorem protocol_iff {a : Activation} {op : Vive.Std.Operation} (rows : a.held.1.1 = []) :
    Scheduler.runProtocol cfg a w op.model yes no = .ok out ↔
      ∃ cmd action, resolve a.frame.slots op = .ok cmd ∧
        runtime.prim cmd a.held w.protocols (event cfg) = some action ∧ response a w op yes no action = out := by
  rw [← optional, protocol_dispatch, strip_eq rows]
  simp only [Option.map_eq_some', Option.bind_eq_some, optional]
  constructor
  · rintro ⟨act,⟨cmd,input,step⟩,done⟩; exact ⟨cmd,act,input,step,done⟩
  · rintro ⟨cmd,act,input,step,done⟩; exact ⟨act,⟨cmd,input,step⟩,done⟩

def input (cfg : RunOptions) (op : Vive.Std.Operation) : Option Request :=
  Interface.Settlement.selected (Typing.authority op) (event cfg)

theorem input_resolved (read : resolve slots op = .ok cmd) :
    Interface.Settlement.selected cmd (event cfg) = input cfg op := by
  cases op <;> try {cases read; rfl}
  obtain ⟨_,_,done⟩ := Result.bind_ok read
  cases done; rfl

inductive Reaction (id : Nat) (d : Territory) (arms : Option Ctx × Option Ctx)
    (a : Activation) (w : World) (op : Vive.Std.Operation) (yes no : Nat)
    (cursor : Cursor) (signal : Option Request) : Task → World → Prop
  | wait (quiet : signal = none) : Reaction id d arms a w op yes no cursor signal (.active a) w
  | next (arm : Language.pick arms ok = some t) (represented : Held id d t x g (cursor.advance signal))
      (valid : (model id).world g) (change : Acts id d w.protocols g cursor signal) :
      Reaction id d arms a w op yes no cursor signal (.active (resume a op yes no ok x)) {w with protocols := g}

variable {id : Nat}

private theorem responds {a : Activation} {w : World}
    (typed : Standard.rules.prim (Typing.authority op) t = some arms)
    (held : Held id d t a.held w.protocols cursor) (valid : (model id).world w.protocols)
    (resolved : resolve a.frame.slots op = .ok cmd) :
    ∃ task v, Scheduler.runProtocol cfg a w op.model yes no = .ok (task,v) ∧
      Reaction id d arms a w op yes no cursor (input cfg op) task v := by
  have permission := (rule_matches resolved t).trans typed
  have signal := input_resolved (cfg := cfg) resolved
  rcases (laws id).primitive (e := event cfg) permission held.fit valid with
    wait | ⟨ok,x,g,t,ran,arm,fit,good,change⟩
  · have silent := (signal.symm.trans (Interface.Settlement.selected_wait wait))
    exact ⟨_,_,(protocol_iff held.rows).mpr ⟨cmd,.wait,resolved,wait,rfl⟩,.wait silent⟩
  · obtain ⟨permits,records⟩ := held.records.linked held.fit permission arm ran
    rw [signal] at permits records
    have result : Held id d t x g (cursor.advance (input cfg op)) := ⟨held.empty,fit,records⟩
    exact ⟨_,_,(protocol_iff held.rows).mpr ⟨cmd,.next ok x g,resolved,ran,by simp [response,strip_eq result.rows]⟩,
      .next arm result good (result.acts change permits)⟩

/-- Under the static permission and the dynamic representation, the only
    precondition for a protocol step is the send operand, if any. A blocked
    channel or publication poll is a successful stuttering step. -/
theorem protocol_progress {a : Activation} {w : World}
    (typed : Standard.rules.prim (Typing.authority op) t = some arms)
    (held : Held id d t a.held w.protocols cursor) (valid : (model id).world w.protocols) :
    (Scheduler.runProtocol cfg a w op.model yes no).isOk ↔ operands a.frame.slots op := by
  rw [← resolve_iff]
  cases input : resolve a.frame.slots op with
  | error e =>
    cases out : Scheduler.runProtocol cfg a w op.model yes no
    · rfl
    obtain ⟨_,_,got,_⟩ := (protocol_iff held.rows).mp out
    rw [input] at got
    contradiction
  | ok cmd =>
    obtain ⟨_,_,ran,_⟩ := responds (cfg := cfg) (yes := yes) (no := no) typed held valid input
    rw [ran]; rfl

theorem protocol_step {a : Activation} {w : World}
    (typed : Standard.rules.prim (Typing.authority op) t = some arms)
    (held : Held id d t a.held w.protocols cursor) (valid : (model id).world w.protocols)
    (ran : Scheduler.runProtocol cfg a w op.model yes no = .ok (task,v)) :
    Reaction id d arms a w op yes no cursor (input cfg op) task v := by
  obtain ⟨_,_,read,_⟩ := (protocol_iff held.rows).mp ran
  obtain ⟨_,_,same,result⟩ := responds (cfg := cfg) (yes := yes) (no := no) typed held valid read
  cases same.symm.trans ran
  exact result

end Vive.Core.Reference.Interleaving.Authority
