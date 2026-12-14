-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Prefix.Reader
import Vive.Core.Reference.Library.UTF8.ASCII.Model
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! The outer loop carries an index at a scalar boundary. Its
    first word decides whether to scan an ASCII prefix. After
    this optional scan the packet loop starts on a scalar boundary. -/
namespace Vive.Core.Reference.Library.UTF8.Raw

open Adapter
def masked (r : Request) := ASCII.wordAt r 0 &&& Bytes.Lanes.high
def rounded (r : Request) := (ASCII.stop r).toUInt64 &&& 0xfffffffffffffff8

inductive Start where | short | mixed | scan (all : Bool)
  deriving DecidableEq
def classify (r : Request) : Start :=
  if 64≤r.len then
    if masked r = 0 then .scan (ASCII.stop r == r.len) else .mixed
  else .short
def ready (r : Request) (a : Start) : Prop :=
  decide (64≤r.len) = decide (a≠.short) ∧
    match a with
    | .short => True
    | .mixed => masked r ≠ 0
    | .scan b => masked r = 0 ∧ (ASCII.stop r == r.len) = b
theorem classified (r : Request) : ready r (classify r) := by
  unfold classify
  split <;> rename_i h
  · split <;> simp_all [ready]
  · simp [ready,h]

inductive Phase where | enter (a : Start) | stop | visit (ok : Bool)
  deriving DecidableEq
def phases : List Phase :=
  [.enter .short,.enter .mixed,.enter (.scan true),.enter (.scan false),.stop,.visit true,.visit false]
theorem covers (k : Phase) : k ∈ phases := by
  cases k <;> simp [phases]
  rename_i a; cases a <;> simp
def condition (x : Cursor) : Phase → Prop
  | .enter a => x.i=0 ∧ ready x.r a
  | .stop => x.room=0
  | .visit b => 0<x.room ∧ validated x.consume = b

structure Input (k : Phase) where
  cur : Cursor
  saved : Slots
  known : condition cur k

def node (x : Cursor) (s : Slots) : Sigma Input :=
  if h : x.room=0 then ⟨.stop,x,s,h⟩ else ⟨.visit (validated x.consume),x,s,Nat.pos_of_ne_zero h,rfl⟩
def entered (r : Request) : Sigma Input := ⟨.enter (classify r),Cursor.start r,#[],rfl,classified r⟩
def Input.live (x : Input (.visit b)) : Live := ⟨x.cur,x.known.1⟩
theorem Input.ok (x : Input (.visit true)) : x.cur.consume.error=none := Option.isNone_iff_eq_none.mp x.known.2
theorem Input.bad (x : Input (.visit false)) : x.cur.consume.error≠none := by
  have h : validated x.cur.consume=false := x.known.2
  intro e; simp [validated,e] at h

inductive Mark where | pos | len | room | bits | used | err | next | first | mask | count | aligned
  deriving DecidableEq
abbrev Slot := Symbol Mark Unit
abbrev Frame := Template Mark Unit
def source : Slot := .object ()
def reg (t : Mark) : Slot := .word (.ref t)
def status (ok : Bool) : Slot := if ok then .vacant else reg .err

def env (x : Input k) : Env Mark Unit :=
  let v := x.cur
  { scalar
      | .pos => v.i.toUInt64 | .len => v.r.len.toUInt64 | .room => v.room.toUInt64
      | .bits => v.packet | .used => v.consume.used.toUInt64 | .err => (v.consume.error.getD 0).toUInt64
      | .next => (v.i+v.consume.used).toUInt64
      | .first => ASCII.wordAt v.r 0 | .mask => masked v.r
      | .count => (ASCII.stop v.r).toUInt64 | .aligned => rounded v.r
    units := match k with | .enter _ => v.r.len | _ => 0
    object _ := .byteView v.r.view
    policy := v.r.policy
    memory _ := v.r.mem
    saved := x.saved }

def slots : Frame := #[source,.vacant,.vacant]
def loopPC := 11
def mid (i : Slot) : Flow.Site Frame Nat :=
  ⟨loopPC,#[source,i,.vacant,.vacant,.vacant,.saved 5,reg .len,.saved 7,.saved 8,.saved 9],0⟩
def site : Phase → Flow.Site Frame Nat
  | .enter _ => ⟨0,slots.enter 7,0⟩
  | _ => mid (reg .pos)
def dst : Phase → Flow.Target Frame Nat
  | .enter (.scan true) => .done ⟨true,#[source,reg .len,.vacant],0⟩
  | .enter (.scan false) => .more (mid (reg .aligned))
  | .enter _ => .more (mid (.word (.lit 0)))
  | .stop => .done ⟨true,#[source,reg .pos,.vacant],0⟩
  | .visit true => .more (mid (reg .next))
  | .visit false => .done ⟨false,#[source,reg .next,reg .err],0⟩

def out (v : Cursor) : Flow.End Slots Memory := ⟨validated v.expected,form v.r v.expected,v.r.mem⟩
def scheme : Flow.Scheme Input Mark Unit where
  world _ := env
  site := site
  result _ x := out x.cur
  target := dst
  potential k x := x.cur.room+(match k with | .enter _ => x.cur.r.len+2 | _ => 1)

end Vive.Core.Reference.Library.UTF8.Raw
