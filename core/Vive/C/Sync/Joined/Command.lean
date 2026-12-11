-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Scheduled.Result
import Vive.Core.Reference.Library.Transfer.Call

/-! Commands of a joined cancellation protocol. A token controls one shared atomic counter. Each invocation names its operands and, for an update, the word observed or written. The symbol and frame at the method boundary are derived from the public protocol. -/
namespace Vive.C.Sync.Joined

open Core.Reference (Value Slots)
open Core.Reference.Library
open Workers (Role)
open Atomic (Reply)
open Scheduled (Note Initialized)

inductive Command where
  | newToken
  | newCounter (seed : UInt64)
  | cloneToken
  | clone
  | compare (start goal : UInt64)
  | signal
  | increase (step : UInt64)
  | check
  | load
  | release
  | releaseToken
  deriving Repr, DecidableEq

def Command.role : Command → Role
  | .newToken => .token .create
  | .newCounter _ => .atomic .create
  | .cloneToken => .token .clone
  | .clone => .atomic .clone
  | .compare .. => .atomic .compare
  | .signal => .token .request
  | .increase _ => .atomic (.modify .add)
  | .check => .token .check
  | .load => .atomic .load
  | .release => .atomic .release
  | .releaseToken => .token .release

structure State where
  token : UInt64 := 0
  count : UInt64 := 0
  old : UInt64 := 0
  policy : Core.RunPolicy := {}
  saved : Slots := #[]

def Command.first (h : State) : Command → UInt64
  | .newCounter seed => seed
  | .cloneToken | .signal | .check | .releaseToken => h.token
  | .newToken => 0
  | _ => h.count

def Command.second : Command → UInt64 | .compare n _ | .increase n => n | _ => 0
def Command.third : Command → UInt64 | .compare _ n => n | _ => 0

def Command.note (s : State) (cmd : Command) := Scheduled.entry cmd.role (cmd.first s) cmd.second cmd.third
def Command.tag (cmd : Command) := Workers.choice cmd.role

inductive Owner | token | count deriving Repr, DecidableEq
abbrev Cell := Adapter.Symbol Unit Owner
abbrev Cells := Adapter.Template Unit Owner
abbrev Point := Transfer.Point Unit Owner

def token : Cell := .object .token
def count : Cell := .object .count
def observed : Cell := .word (.ref ())
def constant (w : UInt64) : Cell := .word (.lit w)

def actor : Cells := #[token,count]

def Command.inputs : Command → Cells
  | .newToken => #[.vacant]
  | .newCounter n => #[constant n,.vacant]
  | .cloneToken => #[token,.vacant]
  | .clone | .load => #[count,.vacant]
  | .signal | .check | .releaseToken => #[token]
  | .compare g x => #[count,constant g,constant x,.vacant]
  | .increase n => #[count,constant n,.vacant]
  | .release => #[count]

def Command.outputs (c : Command) (b : Bool) : Cells :=
  match c with
  | .newToken => if b then #[token] else #[.vacant]
  | .newCounter n => if b then #[constant n,count] else #[constant n,.vacant]
  | .cloneToken => #[token,token]
  | .clone => #[count,count]
  | .signal | .check => #[token]
  | .compare g x => #[count,constant g,constant x,observed]
  | .increase n => #[count,constant n,observed]
  | .load => #[count,observed]
  | .release | .releaseToken => #[.vacant]

theorem Command.size (c : Command) (b : Bool) : (c.outputs b).size = c.inputs.size := by cases c <;> cases b <;> rfl

def Command.changed : Command → Option Cell
  | .newToken => some token
  | .newCounter _ => some count
  | .compare .. | .increase _ | .load => some observed
  | _ => none

def State.after (s : State) (cmd : Command) (v : Reply) : State :=
  let w := v.output.getD 0
  match cmd with
  | .newToken => {s with token := w}
  | .newCounter _ => {s with count := w}
  | .compare .. | .increase _ | .load => {s with old := w}
  | _ => s

def State.owner (s : State) : Owner → Value
  | .token => .record [.record [.word s.token]]
  | .count => .record [.word s.count]

def env (s : State) : Adapter.Env Unit Owner := ⟨fun _ => s.old,s.owner,s.policy,fun _ => {},0,s.saved⟩

theorem initial (s : State) (c : Command) :
    (env s).slots c.inputs = Scheduled.args c.role (c.first s) c.second c.third := by cases c <;> rfl

theorem result (s : State) {c : Command} {v : Reply} (h : Initialized c.role v) :
    (env (s.after c v)).slots (c.outputs (c.tag v)) = Scheduled.result c.role (c.first s) c.second c.third v := by
  obtain ⟨shape,flag⟩ := h
  rcases v with ⟨ok,val⟩
  cases c <;> cases ok <;> cases val <;> first | rfl | contradiction

@[simp] theorem policy (s : State) (c : Command) : (s.after c v).policy = s.policy := by cases c <;> rfl

end Vive.C.Sync.Joined
