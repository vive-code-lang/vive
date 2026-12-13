-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetScan.Model
import Vive.Core.Reference.Library.Adapter.Flow.Reader
import Vive.Core.Reference.Library.Adapter.Structure

/-! Each missed slot shortens the prefix through the first resident. -/
namespace Vive.Core.Reference.Library.SetScan.Walk
open Adapter

structure Cursor extends Request where
  saved : Slots
def Cursor.head (x : Cursor) := x.t.slots[x.at_]?.join
def Cursor.item (x : Cursor) := x.head.getD (.word 0)
def Cursor.next (x : Cursor) (s : Slots) : Cursor :=
  {x with start:=(x.at_+1).toUInt64,saved:=s}
theorem top_fit (x : Request) : x.t.top < UInt64.size :=
  x.t.fits
variable {x : Cursor}
theorem Cursor.step (h : x.at_<x.t.top) (s) : (x.next s).at_ = x.at_+1 := by
  exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h (top_fit x.toRequest))
theorem Cursor.split (h : x.at_<x.t.top) (s) : x.rest=x.head::(x.next s).rest := by
  have lt : x.at_<x.t.slots.length := h
  unfold Request.rest; rw [Cursor.step h]
  change x.t.slots.drop x.at_ = x.t.slots[x.at_]?.join :: x.t.slots.drop (x.at_+1)
  rw [getElem?_pos x.t.slots x.at_ lt]; exact List.drop_eq_getElem_cons lt

inductive Phase where | enter | done | hole | key deriving DecidableEq
def phases : List Phase := [.enter,.done,.hole,.key]
theorem covers (k : Phase) : k∈phases := by cases k <;> decide
def claim (x : Cursor) : Phase → Prop
  | .enter => True
  | .done => ¬x.at_<x.t.top
  | .hole => x.at_<x.t.top ∧ x.head=none
  | .key => x.at_<x.t.top ∧ x.head=some x.item
abbrev Input k := {x // claim x k}
def entered (x : Request) : Sigma Input := ⟨.enter,⟨x,#[]⟩,True.intro⟩
def node (x : Cursor) : Sigma Input :=
  if h : x.at_<x.t.top then
    if z : x.head.isNone then ⟨.hole,x,h,by cases e:x.head <;> simp_all⟩ else
      ⟨.key,x,h,by cases e:x.head <;> simp_all [Cursor.item]⟩
  else ⟨.done,x,h⟩

inductive Mark where | mask | top | free | slot | next | stop | count | left | after deriving DecidableEq
inductive Data where | row | dir | key | output deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Data
def num (m : Mark) : Part := .word (.ref m)
def reg (m : Mark) : Slot := .word (.ref m)
def view (p : Part) : Slot := .object (.ref p)
def table := view (.tuple [.atom .row,.atom .dir,num .mask,num .top,num .free])
def row := view (.atom .row)
def key := view (.atom .key)
def env (x : Cursor) : Env Mark Data where
  scalar
    | .mask => x.t.mask | .top => x.t.top.toUInt64 | .free => x.t.free
    | .slot => x.start | .next => (x.at_+1).toUInt64 | .stop => x.stop.toUInt64
    | .count => x.t.count.toUInt64 | .left => x.remaining.toUInt64 | .after => x.advance.remaining.toUInt64
  object
    | .row => x.t.storage | .dir => x.t.dir | .key => x.item | .output => x.hit.2.getD (.word 0)
  policy := x.policy
  memory _ := x.mem
  units := 0
  saved := x.saved
abbrev world (k) := World.structured (fun x : Input k => env x.val)
def frame (m : Mark) (out : Slot) : Frame := #[table,reg m,out]
def mid (m : Mark) : Flow.Site Frame Nat :=
  ⟨2,#[table,reg m,.vacant,reg .top,row,.saved 5],0⟩
def site : Phase → Flow.Site Frame Nat
  | .enter => ⟨0,(frame .slot .vacant).enter 3,0⟩
  | _ => mid .slot
def dst : Phase → Flow.Target Frame Nat
  | .enter => .more (mid .slot)
  | .hole => .more (mid .next)
  | .key => .done ⟨true,frame .next key,0⟩
  | .done => .done ⟨false,frame .slot .vacant,0⟩
def answer (x : Cursor) : Flow.End Slots Memory :=
  ⟨x.hit.2.isSome,x.frame x.stop.toUInt64 x.hit.2,x.mem⟩
def scheme : Flow.Scheme Input Mark Part where
  world := world
  site := site
  result _ x := answer x.val
  potential k x := x.val.hit.1+(if k=.enter then 2 else 1)
  target := dst

private theorem policy (x : Cursor) : scheme.invariant.policy (node x)=x.policy := by
  unfold node; split <;> first | rfl | split <;> rfl
private theorem result (x : Cursor) : scheme.invariant.result (node x)=answer x := by
  unfold node; split <;> first | rfl | split <;> rfl
private theorem cost (x : Cursor) : scheme.invariant.potential (node x)=x.hit.1+1 := by
  unfold node; split <;> first | rfl | split <;> rfl
private theorem state (x : Cursor) :
    scheme.invariant.state (node x)=(mid .slot).eval (env x).structured := by
  unfold node; split <;> first | rfl | split <;> rfl
private theorem render (x : Cursor) (m : Mark) (s : Slots) :
    scheme.invariant.state (node {x with start:=(env x).scalar m,saved:=s}) =
    (mid m).eval ((env x).structured.withSaved s) := by
  rw [state]
  simp only [Flow.Site.eval,mid,Env.slots,List.map_toArray,List.map_cons,List.map_nil,Env.value,reg,Env.number,
    env,Env.structured,Env.withSaved,table,row,view,num,Payload.value]
  rfl

theorem sound : scheme.soundFor true := by
  intro k item s
  let x := item.val
  have h : claim x k := item.property
  change scheme.invariant.progress ⟨k,item⟩ 0 ((dst k).destination true (world k item) s)
  cases k with
  | enter =>
    let y := {x with saved:=s}
    refine ⟨node y,policy y,result y,render x .slot s,?_⟩
    rw [cost]; change 1+(x.hit.1+1) ≤ x.hit.1+2; omega
  | done =>
    have empty : x.rest=[] := List.drop_eq_nil_of_le (Nat.le_of_not_gt h)
    have hit : x.hit=(0,none) := by unfold Request.hit;rw [empty];rfl
    have stop : x.stop.toUInt64=x.start := by unfold Request.stop;rw [hit];exact UInt64.ofNat_toNat
    refine ⟨?_,Nat.le_add_left ..⟩
    change answer x = _; unfold answer; rw [stop,hit]; rfl
  | hole =>
    let y := x.next s
    have hit : x.hit=(y.hit.1+1,y.hit.2) := by unfold Request.hit;rw [Cursor.split h.1 s,h.2];rfl
    have stop : x.stop=y.stop := by
      unfold Request.stop
      have advanced : y.at_=x.at_+1 := Cursor.step h.1 s
      rw [advanced,hit];omega
    have ans : answer y=answer x := by unfold answer; rw [stop,hit];rfl
    refine ⟨node y,policy y,(result y).trans ans,render x .next s,?_⟩
    rw [cost];change 1+(y.hit.1+1) ≤ x.hit.1+1
    rw [hit];omega
  | key =>
    have hit : x.hit=(1,some x.item) := by unfold Request.hit;rw [Cursor.split h.1 s,h.2];rfl
    refine ⟨?_,Nat.le_add_left ..⟩
    change answer x = _; unfold answer Request.stop; rw [hit]; rfl
end Vive.Core.Reference.Library.SetScan.Walk
