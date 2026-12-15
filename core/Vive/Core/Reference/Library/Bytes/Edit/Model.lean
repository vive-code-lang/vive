-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Paint
import Vive.Core.Reference.Library.Bytes.Reverse.Contents
import Vive.Core.Reference.Library.Adapter.Cases

/-! Both mutable edits return the view’s length. Their
    exact post-memory is a pointwise fill or a reversal of
    the input bytes, confined to the selected view. -/
namespace Vive.Core.Reference.Library.Bytes.Edit

open Adapter
inductive Query where | fill | reverse deriving DecidableEq
def Query.name : Query → String | .fill => "fill" | .reverse => "reverse"
structure Request where
  v : ByteView
  m : Memory
  policy : RunPolicy
  b : UInt8
  valid : Backed m v
  external : v.external
  size : sized v
def content (q : Query) (x : Request) : Nat → UInt8 := match q with
  | .fill => fun _ => x.b
  | .reverse => Reverse.content x.v x.m
def final (q : Query) (x : Request) := paint x.v x.m (content q x)
theorem edited (q) (x : Request) : Edited x.v x.m (final q x) (content q x) := painted x.valid x.external _
def fields (q : Query) (view value result : α) := if q=.fill then #[view,value,result] else #[view,result]
def args (q : Query) (x : Request) := fields q (view x.v) (word x.b.toUInt64) none
def output (q : Query) (x : Request) := fields q (view x.v) (word x.b.toUInt64) (word x.v.length.toUInt64)
def units (q : Query) (v : ByteView) := match q with
  | .fill => v.length
  | .reverse => (v.length+1)/2
def spec (q : Query) (x : Request) : Call := ⟨args q x,x.m,x.policy,units q x.v,true,output q x,final q x⟩

/-! One scalar edit visits a prefix or a pair of ends. The middle
    element in an odd reversal consumes a turn without a write. -/
namespace Loop
open Reverse (mirror)

def stage (q : Query) (r : Request) (m : Memory) (i : Nat) : Prop :=
  match q with
  | .fill => Edited r.v r.m m (fun j => if j < i then r.b else Bytes.byte r.m r.v j)
  | .reverse => Reverse.Stage r.v r.m m i

theorem start (q) (r : Request) : stage q r r.m 0 := by
  cases q
  · exact (Edited.same ..).agrees (by simp)
  · exact Reverse.Stage.start

theorem finish (s : stage q r m (units q r.v)) : m = final q r := by
  apply Edited.unique _ (edited q r)
  cases q
  · exact s.agrees (fun _ hit => if_pos hit)
  · exact s.finish (by simp only [units];omega)

inductive Turn where | enter | lap (pair : Bool) | stop
def here (q : Query) (r : Request) (i : Nat) : Turn → Prop
  | .enter => i=0
  | .stop => i=units q r.v
  | .lap pair => i<units q r.v ∧ (q=.reverse → decide (i<mirror r.v i)=pair)

structure Point (q : Query) (turn : Turn) where
  r : Request
  m : Memory
  i : Nat
  saved : Slots
  path : here q r i turn

def writes (q : Query) (pair : Bool) := if q=.fill then 1 else if pair then 2 else 0
def Point.memory (d : Point q t) : Nat → Memory
  | 0 => d.m
  | 1 => write d.m d.r.v d.i (if q=.fill then d.r.b else Reverse.content d.r.v d.m d.i)
  | _ => Reverse.swap d.r.v d.m d.i

theorem Point.inside (d : Point q (.lap b)) : d.i < d.r.v.length := by
  have h := d.path.1
  cases q <;> simp only [units] at h <;> omega

theorem Point.next (d : Point q (.lap b)) (s : stage q d.r d.m d.i) :
    stage q d.r (d.memory (writes q b)) (d.i+1) := by
  have inside := d.inside
  have valid := d.r.valid.nonempty inside
  cases q
  · apply (s.write valid inside d.r.b d.r.external).agrees
    intro j _
    split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)
  · have hit := d.path.2 rfl
    cases b
    · have le := of_decide_eq_false hit
      have lt := d.path.1
      have same : mirror d.r.v d.i=d.i := by simp only [units,mirror] at *;omega
      exact s.middle inside same
    · exact s.swap valid d.r.external (of_decide_eq_true hit)

end Loop
end Vive.Core.Reference.Library.Bytes.Edit
