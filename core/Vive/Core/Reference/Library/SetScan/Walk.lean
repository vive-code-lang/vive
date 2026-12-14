-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetScan.Visit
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
inductive Data where | row | dir | key | output | taken deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Data
def num (m : Mark) : Part := .word (.ref m)
def reg (m : Mark) : Slot := .word (.ref m)
def view (p : Part) : Slot := .object (.ref p)
def owner (taken : Bool) : Part := .tuple [.atom (if taken then .taken else .row),.atom .dir,num .mask,num .top,num .free]
def table := view (owner false)
def token (taken : Bool) (m : Part) : Part := .tuple [owner taken,m]
def visit : Part := .tuple [token true (num .next),num .slot,.atom .key]
def row := view (.atom .row)
def key := view (.atom .key)
def env (x : Cursor) : Env Mark Data where
  scalar
    | .mask => x.t.mask | .top => x.t.top.toUInt64 | .free => x.t.free
    | .slot => x.start | .next => (x.at_+1).toUInt64 | .stop => x.stop.toUInt64
    | .count => x.t.count.toUInt64 | .left => x.remaining.toUInt64 | .after => x.advance.remaining.toUInt64
  object
    | .row => x.t.storage | .dir => x.t.dir | .key => x.item | .output => x.hit.2.getD (.word 0)
    | .taken => x.t.taken x.at_
  policy := x.policy
  memory _ := x.mem
  units := 0
  saved := x.saved
abbrev world (k) := World.structured (fun x : Input k => env x.val)
def frame (m : Mark) (out : Slot) : Frame := #[table,reg m,out]
def locals (own : Bool) := if own then 9 else 3
def start (own : Bool) : Frame :=
  if own then #[(token false (num .slot)).symbol,.vacant] else frame .slot .vacant
def mid (own : Bool) (m : Mark) : Flow.Site Frame Nat :=
  let slots := if own then
      #[.vacant,.vacant,.vacant,.saved 3,.vacant,reg m,.object (.atom .row),.object (.atom .dir),reg .mask,reg .top,reg .free]
    else #[table,reg m,.vacant,reg .top,row,.saved 5]
  ⟨2,slots,0⟩
def site (own : Bool) : Phase → Flow.Site Frame Nat
  | .enter => ⟨0,(start own).enter (locals own),0⟩
  | _ => mid own .slot
def dst (own : Bool) : Phase → Flow.Target Frame Nat
  | .enter => .more (mid own .slot)
  | .hole => .more (mid own .next)
  | .key => .done ⟨true,if own then #[.vacant,visit.symbol] else frame .next key,0⟩
  | .done => .done ⟨false,start own,0⟩
def payload (own : Bool) (x : Request) := if own then x.visit.call else spec x
def answer (own : Bool) (x : Cursor) : Flow.End Slots Memory :=
  ⟨x.hit.2.isSome,(payload own x.toRequest).out,x.mem⟩
def scheme (own : Bool) : Flow.Scheme Input Mark Part where
  world := world
  site := site own
  result _ x := answer own x.val
  potential k x := x.val.hit.1+(if k=.enter then 2 else 1)
  target := dst own

private theorem atNode (own : Bool) (x : Cursor) :
    let inv := (scheme own).invariant
    inv.policy (node x)=x.policy ∧ inv.result (node x)=answer own x ∧
      inv.potential (node x)=x.hit.1+1 ∧ inv.state (node x)=(mid own .slot).eval (env x).structured := by
  unfold node;split <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | split <;> exact ⟨rfl,rfl,rfl,rfl⟩
private theorem render (own : Bool) (x : Cursor) (m : Mark) (s : Slots) :
    (scheme own).invariant.state (node {x with start:=(env x).scalar m,saved:=s}) =
    (mid own m).eval ((env x).structured.withSaved s) := by
  rw [(atNode ..).2.2.2]
  cases own <;> rfl

theorem sound (own : Bool) : (scheme own).soundFor true := by
  intro k item s
  let x := item.val
  have h : claim x k := item.property
  change (scheme own).invariant.progress ⟨k,item⟩ 0 ((dst own k).destination true (world k item) s)
  cases k with
  | enter =>
    let y := {x with saved:=s}
    obtain ⟨p,r,c,_⟩ := atNode own y
    refine ⟨node y,p,r,render own x .slot s,?_⟩
    rw [c]; change 1+(x.hit.1+1) ≤ x.hit.1+2; omega
  | done =>
    have empty : x.rest=[] := List.drop_eq_nil_of_le (Nat.le_of_not_gt h)
    have hit : x.hit=(0,none) := by unfold Request.hit;rw [empty];rfl
    have stop : x.stop.toUInt64=x.start := by unfold Request.stop;rw [hit];exact UInt64.ofNat_toNat
    refine ⟨?_,Nat.le_add_left ..⟩
    change answer own x=_
    cases own <;> simp only [answer,payload,spec,Request.visit,Adapter.Visit.call,stop,hit] <;> rfl
  | hole =>
    let y := x.next s
    have hit : x.hit=(y.hit.1+1,y.hit.2) := by unfold Request.hit;rw [Cursor.split h.1 s,h.2];rfl
    have stop : x.stop=y.stop := by
      unfold Request.stop
      have advanced : y.at_=x.at_+1 := Cursor.step h.1 s
      rw [advanced,hit];omega
    have ans : answer own y=answer own x := by
      cases own <;> simp only [answer,payload,spec,Request.visit,Adapter.Visit.call,stop,hit] <;> rfl
    obtain ⟨p,r,c,_⟩ := atNode own y
    refine ⟨node y,p,r.trans ans,render own x .next s,?_⟩
    rw [c];change 1+(y.hit.1+1) ≤ x.hit.1+1
    rw [hit];omega
  | key =>
    have hit : x.hit=(1,some x.item) := by unfold Request.hit;rw [Cursor.split h.1 s,h.2];rfl
    refine ⟨?_,Nat.le_add_left ..⟩
    change answer own x=_
    cases own <;> simp only [answer,payload,spec,Request.visit,Adapter.Visit.call,Request.stop,hit,
      Nat.add_sub_cancel,Table.visit,Request.at_,UInt64.ofNat_toNat] <;> rfl
end Vive.Core.Reference.Library.SetScan.Walk
