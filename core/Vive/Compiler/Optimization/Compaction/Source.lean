-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Steps
import Vive.Core.Reference.Primitive.Eval

/-! Resolve the two slot roles of a compaction instruction and relate its
logical reply to the complete Reference effect, including vacated slots. -/
namespace Vive.Compiler.Optimization.Compaction
open Core Core.Reference C.Compaction

inductive Kind where
  | start (first : Arg)
  | stop | next | nextBack | keep | last
  deriving DecidableEq

structure Request where
  kind : Kind
  cursor : Nat
  item : Nat
  deriving DecidableEq

namespace Request

def op (q : Request) : Op :=
  match q.kind with
  | .start a => .compactOpen q.cursor q.item a
  | .stop => .compactClose q.item q.cursor
  | .next => .compactNext q.cursor q.item
  | .nextBack => .compactNextBack q.cursor q.item
  | .keep => .compactKeep q.cursor q.item
  | .last => .compactLast q.item q.cursor

def ofOp : Op → Option Request
  | .compactOpen i j a => some ⟨.start a,i,j⟩
  | .compactClose j i => some ⟨.stop,i,j⟩
  | .compactNext i j => some ⟨.next,i,j⟩
  | .compactNextBack i j => some ⟨.nextBack,i,j⟩
  | .compactKeep i j => some ⟨.keep,i,j⟩
  | .compactLast j i => some ⟨.last,i,j⟩
  | _ => none

theorem ofOp_eq_iff : ofOp ins = some q ↔ ins = q.op := by
  constructor
  · cases ins <;> intro hit <;> cases hit <;> rfl
  · rintro rfl
    cases q with
    | mk k _ _ => cases k <;> rfl

def inputs (q : Request) (slots : Slots) : Result (Nat × LogicalCall Value) := do
  match q.kind with
  | .start a =>
    let (cap,cells) ← readBuffer slots q.item
    let n ← readArg slots a
    return (cap,.start cells n.toNat)
  | .stop =>
    let (cap,c) ← readCompact slots q.cursor
    return (cap,.stop c)
  | .next =>
    let (cap,c) ← readCompact slots q.cursor
    return (cap,.next c)
  | .nextBack =>
    let (cap,c) ← readCompact slots q.cursor
    return (cap,.nextBack c)
  | .keep =>
    let (cap,c) ← readCompact slots q.cursor
    let x ← liveAt slots q.item
    return (cap,.keep c x)
  | .last =>
    let (cap,c) ← readSharedCompact slots q.cursor
    return (cap,.last c)

def reply (q : Request) (slots : Slots) (cap : Nat) (out : LogicalReply Value) (mem : Memory) : Effect :=
  let updated := match out with
    | .refused => slots
    | .opened c => (slots.set! q.item none).set! q.cursor (some (.compact cap c))
    | .closed xs => (slots.set! q.cursor none).set! q.item (some (.buffer cap xs))
    | .taken c x => (slots.set! q.cursor (some (.compact cap c))).set! q.item (some x)
    | .kept c => (slots.set! q.cursor (some (.compact cap c))).set! q.item none
    | .borrowed x => slots.set! q.item (some (.reference x))
  ⟨out.success,updated,mem⟩

variable {q : Request}

theorem run_eq : runOp policy slots mem q.op = (do
    let (cap,call) ← q.inputs slots
    return q.reply slots cap call.apply mem) := by
  obtain ⟨kind,i,j⟩ := q
  cases kind with
  | start a =>
    cases h : readBuffer slots j <;> cases r : readArg slots a <;>
      simp [op,inputs,runOp,h,r,LogicalCall.apply,bind,Except.bind,pure,Except.pure]
    split <;> split <;> first | rfl | omega
  | keep =>
    cases h : readCompact slots i <;> cases r : liveAt slots j <;>
      simp only [op,inputs,runOp,h,r,LogicalCall.apply,bind,Except.bind,pure,Except.pure]
    rename_i c x
    cases c.2.keep x <;> rfl
  | last =>
    cases h : readSharedCompact slots i <;>
      simp only [op,inputs,runOp,h,LogicalCall.apply,bind,Except.bind,pure,Except.pure]
    rename_i c
    cases c.2.kept.back? <;> rfl
  | stop | next | nextBack =>
    cases h : readCompact slots i <;>
      simp only [op,inputs,runOp,h,LogicalCall.apply,bind,Except.bind,pure,Except.pure]
    rename_i c
    first
    | solve | cases c.2.close <;> rfl
    | solve | cases c.2.next <;> rfl
    | cases c.2.nextBack <;> rfl

theorem step (args : q.inputs slots = .ok (cap,call)) :
    runOp policy slots mem q.op = .ok (q.reply slots cap call.apply mem) := by
  rw [run_eq,args]
  rfl

end Request
end Vive.Compiler.Optimization.Compaction
