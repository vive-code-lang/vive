-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Prefix.Reader
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! The outer loop carries an index at a scalar boundary. Its
    selected frame also contains the original borrowed view,
    its length and a private room register. -/
namespace Vive.Core.Reference.Library.UTF8.Raw

open Adapter
inductive Phase where | enter | stop | visit (ok : Bool)
  deriving DecidableEq
def phases : List Phase := [.enter,.stop,.visit true,.visit false]
theorem covers (k : Phase) : k ∈ phases := by
  cases k <;> simp [phases]
def condition (x : Cursor) : Phase → Prop
  | .enter => x.i=0
  | .stop => x.room=0
  | .visit b => 0<x.room ∧ validated x.consume = b

structure Input (k : Phase) where
  cur : Cursor
  saved : Slots
  known : condition cur k

def node (x : Cursor) (s : Slots) : Sigma Input :=
  if h : x.room=0 then ⟨.stop,x,s,h⟩ else ⟨.visit (validated x.consume),x,s,Nat.pos_of_ne_zero h,rfl⟩
def entered (r : Request) : Sigma Input := ⟨.enter,Cursor.start r,#[],rfl⟩
def Input.live (x : Input (.visit b)) : Live := ⟨x.cur,x.known.1⟩
theorem Input.ok (x : Input (.visit true)) : x.cur.consume.error=none := Option.isNone_iff_eq_none.mp x.known.2
theorem Input.bad (x : Input (.visit false)) : x.cur.consume.error≠none := by
  have h : validated x.cur.consume=false := x.known.2
  intro e; simp [validated,e] at h

inductive Mark where | pos | len | room | bits | used | err | next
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
    object _ := .byteView v.r.view
    policy := v.r.policy
    memory _ := v.r.mem
    saved := x.saved }

def slots : Frame := #[source,.vacant,.vacant]
def mid (i : Slot) : Flow.Site Frame Nat := ⟨2,#[source,i,.vacant,.vacant,.vacant,reg .len,.saved 6],0⟩
def site : Phase → Flow.Site Frame Nat
  | .enter => ⟨0,slots.enter 4,0⟩
  | _ => mid (reg .pos)
def dst : Phase → Flow.Target Frame Nat
  | .enter => .more (mid (.word (.lit 0)))
  | .stop => .done ⟨true,#[source,reg .pos,.vacant],0⟩
  | .visit true => .more (mid (reg .next))
  | .visit false => .done ⟨false,#[source,reg .next,reg .err],0⟩

def out (v : Cursor) : Flow.End Slots Memory := ⟨validated v.expected,form v.r v.expected,v.r.mem⟩
def scheme : Flow.Scheme Input Mark Unit where
  world _ := env
  site := site
  result _ x := out x.cur
  target := dst
  potential k x := x.cur.room+(if k=.enter then 2 else 1)

end Vive.Core.Reference.Library.UTF8.Raw
