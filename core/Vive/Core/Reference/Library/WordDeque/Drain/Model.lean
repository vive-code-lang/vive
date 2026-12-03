-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Close.Model
import Vive.Core.Reference.Library.WordDeque.Drain.Bounds

/-! The public constructor and finish operation transfer custody
    through a tagged result. The two endpoint operations edit the
    same owner and copy out one word. Release consumes the backing. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Drain
open Adapter

def interval (r : Request) : Window := ⟨r.a.toNat,r.b.toNat⟩
def created (r : Request) := Cursor.create r.deq (interval r)
def permits (r : Request) := (interval r).Valid r.deq
instance (r : Request) : Decidable (permits r) :=
  decidable_of_iff ((interval r).first ≤ (interval r).stop ∧ (interval r).stop ≤ r.deq.len)
    ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.order,h.bound⟩⟩

theorem valid (h : permits r) : (created r).Valid := Cursor.create_valid r.valid h
def choice (good : Bool) (receiver : Value) := some (Value.record [.word (if good then 0 else 1),receiver])
def startInput (r : Request) := #[some r.deq.owner,word r.a,word r.b,none]
def startOut (r : Request) :=
  #[none,word r.a,word r.b,if permits r then choice true (created r).owner else choice false r.deq.owner]
def start (r : Request) : Call := ⟨startInput r,r.mem,r.policy,0,true,startOut r,r.mem⟩

def view (d : Cursor) := Value.reference d.owner
def length (r : Context) : Call :=
  ⟨#[some (view r.d),none,none],r.mem,r.policy,0,true,#[some (view r.d),word 0,word r.d.left.toUInt64],r.mem⟩

def advanceRaw (s : Side) (r : Context) : Call :=
  let got := r.d.observed s
  ⟨#[some r.d.owner,none],r.mem,r.policy,0,got.isSome,#[some (r.d.next s).owner,got.map Value.word],r.mem⟩
def advance (s : Side) (r : Context) : Call :=
  let got := r.d.observed s
  ⟨#[some r.d.owner,none,none],r.mem,r.policy,0,true,
    #[some (r.d.next s).owner,word (if got.isSome then 0 else 1),word (got.getD 0)],r.mem⟩
def releaseCost (d : Cursor) := d.left + if d.width=0 then 0 else min d.selected.first d.excess
def releaseMem (r : Context) := r.d.v.disposed r.mem
def closeResult (d : Cursor) := if d.active then choice false d.owner else choice true d.finish.owner
def finish (r : Context) : Call := ⟨#[some r.d.owner,none],r.mem,r.policy,r.d.cost,true,#[none,closeResult r.d],r.mem⟩
def discard (r : Context) : Call :=
  ⟨#[some r.d.owner,none,none],r.mem,r.policy,releaseCost r.d,true,#[none,word 0,word 0],releaseMem r⟩

inductive Operation where | create | len | next (s : Side) | finishEmpty | release
  deriving DecidableEq
def Operation.all : List Operation := [.create,.len,.next .front,.next .back,.finishEmpty,.release]
theorem Operation.covers (q : Operation) : q ∈ all := by rcases q with _ | _ | (_ | _) | _ | _ <;> decide
def Operation.name : Operation → String
  | .create => "drain" | .len => "drain_len" | .next .front => "drain_next" | .next .back => "drain_next_back"
  | .finishEmpty => "drain_finish_empty" | .release => "release_drain"
def Operation.Input : Operation → Type | .create => Request | _ => Context
def Operation.spec : (q : Operation) → q.Input → Call
  | .create => start | .len => length | .next s => advance s | .finishEmpty => finish | .release => discard
def Operation.shape (q : Operation) (proc : CheckedProc) :=
  let args := proc.decl.args.map fun x => (x.ty,x.live)
  match q,args with
  | .create,[(.named "Deque" [.word],true),(.word,true),(.word,true),(.named _ [],false)] => true
  | .finishEmpty,[(.named "DequeDrain" [.word],true),(.named _ [],false)] => true
  | .len,_ => args == Adapter.formals (.ref Cursor.ty) 0
  | .next _,_ | .release,_ => args == Adapter.formals Cursor.ty 0
  | _,_ => false
structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) where
  formals : q.shape proc
  worker : Implementation q.spec p proc

end Drain

end Vive.Core.Reference.Library.WordDeque
