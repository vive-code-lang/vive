-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Typed.Sample
import Vive.Core.Reference.Library.SharedCell.Creation.Certificate

/-! The actual typed arguments, provider request and staged output for each shared-cell method. These are the slot layouts already used by the standard library’s transfer proof. The element is an arbitrary typed value. -/
namespace Vive.C.Sync.Carried.Typed

open Core.Reference Interleaving
open Core.Reference.Library
open SharedCell (Content world Cells atom share held key)
open Scheduler (World Activation)
open Segments (Clock span)
open Runtime (Installed driver)
open Adapter (Env Payload Fields)
variable {p : Core.Checked} {x : Sample} {r : Role} {s : Scenario} {d : Decision}

variable {lib : Installed text} {e : Runtime.Choices} {h k : Host}
open SharedCell (full)

def inputs : Role → Cells | .create => SharedCell.Creation.inputs | .call op => op.inputs

def outputs (r : Role) (ok : Bool) : Cells :=
  match r with
  | .create => if ok then #[.vacant,share,share] else inputs r
  | .call op => op.outputs ok

def args (x : Sample) : Role → Slots
  | .create => #[some x.item,none,none]
  | .call op => op.args x.key x.item

def slots (x : Sample) (r : Role) (ok : Bool) := (world x).slots (outputs r ok)

def reply (r : Role) (ok : Bool) : Cells :=
  match r with
  | .create => if ok then #[.vacant,key] else SharedCell.Creation.raw
  | .call op => op.reply ok

def raw (x : Sample) (r : Role) (ok : Bool) : Slots :=
  match r with
  | .create => if ok then #[none,some (.word x.key)] else #[some (full x.item),none]
  | .call op => op.raw x.key x.item ok

theorem initial_eq (x : Sample) (r : Role) : (world x).slots (inputs r) = args x r := by
  cases r <;> first | rfl | exact SharedCell.args_eq _ _

theorem raw_eq (x : Sample) (r : Role) (ok : Bool) : (world x).slots (reply r ok) = raw x r ok := by
  cases r
  · cases ok <;> rfl
  · exact SharedCell.raw_eq _ _ _

def question (r : Role) (ok : Bool) : Segments.Request Unit Obj := ⟨r.symbol,reply r false,ok,reply r ok⟩
def op : Role → Shared.Op | .create => .create | .call o => Shared.fromPublic o

theorem name_eq (r : Role) : (op r).symbol = r.symbol := by cases r <;> first | rfl | exact Shared.name _

def options (x : Sample) (r : Role) (e : Runtime.Choices) (h : Host) := e r.symbol (raw x r false) h
def request_ (x : Sample) (r : Role) (f : Shared.External) := r.request f x.key (full x.item)
def answer_ (x : Sample) (r : Role) (ok : Bool) := r.answer x.key (full x.item) ok

theorem decode (x : Sample) (r : Role) : Shared.decode f (op r) (raw x r false) = some (request_ x r f) := by
  cases r <;> first | rfl | (rename_i o; cases o <;> rfl)

theorem stages (x : Sample) (r : Role) (ok : Bool) :
    (request_ x r f).effect m (answer_ x r ok) = some ⟨ok,raw x r ok,m⟩ := by
  cases ok <;> cases r <;> first | rfl | (rename_i o; cases o <;> rfl)

def call (x : Sample) (r : Role) (e : Runtime.Choices) (h : Host) := request_ x r (options x r e h)

def Received (x : Sample) (r : Role) (ok : Bool) (_lib : Installed text) (e : Runtime.Choices) (h k : Host) :=
  ∃ out valid, Shared.Transition h.heap (call x r e h) out ∧ out.reply = answer_ x r ok ∧ k = h.update (call x r e h) out valid

theorem send {x : Sample} (lib : Installed text)
    (pred : Shared.Transition h.heap (call x r e h) ⟨table,answer_ x r ok,events⟩) :
    ∃ k, Received x r ok lib e h k ∧ k.heap = table := by
  let next := pred.live h.valid
  exact ⟨_,⟨_,next,pred,rfl,rfl⟩,rfl⟩

theorem Received.answers (sent : Received x r ok lib e h k) (m : Memory) :
    (question r ok).replied (world (x.withMem m)) (driver lib e) h k := by
  obtain ⟨out,valid,pred,reply_,rfl⟩ := sent
  have ready := pred.ready
  have ran := pred.executes lib.shared
  unfold Segments.Request.replied question
  dsimp only
  rw [cells,cells,raw_eq,raw_eq]
  intro dec target
  unfold driver; rw [target]
  dsimp only
  rw [←name_eq,Runtime.shared_eq,decode,name_eq]
  change Runtime.shared lib.shared h (call x r e h) m = _
  unfold Runtime.shared
  rw [dif_pos ready]
  rw [lib.shared.run] at ran
  split
  · rename_i impossible; cases ran.symm.trans impossible
  · rename_i t found
    cases ran.symm.trans found
    rw [reply_]
    exact congrArg (fun v => Except.ok (v,h.update _ out valid)) (stages x r ok)

end Vive.C.Sync.Carried.Typed
