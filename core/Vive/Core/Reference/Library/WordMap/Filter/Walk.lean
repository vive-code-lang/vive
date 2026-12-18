-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Filter.Keep
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! The reverse search stops at the original vacancy. The forward
    search advances in cyclic order up to the next occupied bucket. -/
namespace Vive.Core.Reference.Library.WordMap.Filter.Walk
open Adapter
variable {K : Type} [KeyForm K]

def spec (x : Cursor K) : Call :=
  let args := #[some x.token,none,none]
  let out := if x.live then #[none,some x.ticket,some x.item.value] else args
  ⟨args,x.mem,x.policy,x.units,x.live,out,x.mem⟩
def answer (x : Cursor K) : Flow.End Slots Memory := ⟨x.live,(spec x).out,x.mem⟩

inductive Phase where | empty | fresh | active | back (used : Bool) | seek (found : Bool)
  deriving DecidableEq
def phases : List Phase := [.empty,.fresh,.active,.back true,.back false,.seek false,.seek true]
theorem covers (k : Phase) : k∈phases := by cases k <;> simp [phases]
structure Pass (K : Type) [KeyForm K] where
  x : Cursor K
  i : Nat
  saved : Slots

def claim (t : Pass K) : Phase → Prop
  | .empty => ¬t.x.live
  | .fresh => t.x.live ∧ t.x.start=none
  | .active => t.x.live ∧ t.x.start.isSome
  | .back b => t.x.live ∧ t.x.start=none ∧ t.x.cut≤t.i ∧ t.i<t.x.t.width ∧ decide (t.x.cut<t.i)=b
  | .seek b => t.x.live ∧ t.x.rank≤t.i ∧ t.i≤t.x.index ∧ decide (t.i=t.x.index)=b
variable (K) in
abbrev Input (k) := {t : Pass K // claim t k}
def entered (x : Cursor K) : Sigma (Input K) :=
  let t := Pass.mk x 0 #[]
  if h : x.live then if e : x.start=none then ⟨.fresh,t,h,e⟩ else ⟨.active,t,h,by change x.start.isSome;cases h:x.start <;> simp_all⟩
  else ⟨.empty,t,h⟩
def back {x : Cursor K} (h : x.live) (e : x.start=none) (a : x.cut≤i) (b : i<x.t.width) (s : Slots) :
    Sigma (Input K) := ⟨.back (decide (x.cut<i)),⟨x,i,s⟩,h,e,a,b,rfl⟩
def seek {x : Cursor K} (h : x.live) (a : x.rank≤i) (b : i≤x.index) (s : Slots) :
    Sigma (Input K) := ⟨.seek (decide (i=x.index)),⟨x,i,s⟩,h,a,b,rfl⟩

inductive Mark where | start | mask | count | less | addr | dec | inc | prev | next | hash deriving DecidableEq
inductive Data where | row | hole | key | item deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Frame := Structured Mark Data
def num (m : Mark) : Part := .word (.ref m)
def reg (m : Mark) : Symbol Mark Part := .word (.ref m)
def state (d : Data) (p l : Mark) : Part := .tuple [.atom d,num .mask,num p,num l]
def ticket : Part := .tuple [state .hole .addr .less,num .hash,.atom .key]
def bucket : Part := .tuple [num .hash,.atom .key,.atom .item]
def address (t : Pass K) : Phase → Nat
  | .back _ => t.i
  | _ => t.x.place t.i
def env (k : Phase) (w : Input K k) : Env Mark Data :=
  let t := w.val
  let x := t.x
  let i := address t k
  {scalar
    | .start => x.begin_.toUInt64 | .mask => mask x.t.width | .count => x.pending.length.toUInt64
    | .less => x.left | .hash => x.item.hash | .addr => i.toUInt64
    | .dec => i.toUInt64-1 | .inc => i.toUInt64+1
    | .prev => (i-1).toUInt64 | .next => (next x.t.width i).toUInt64
   object
    | .row => x.t.storage x.read | .hole => x.hole.storage x.read | .key => x.item.key | .item => x.item.value
   policy := x.policy,memory _ := x.mem,saved:=t.saved}
variable (K) in
abbrev world (k) := World.structured (env (K:=K) k)
def args : Frame := #[(state .row .start .count).symbol,.vacant,.vacant]
def mid (pc : Nat) (m : Mark) : Flow.Site Frame Nat :=
  ⟨pc,#[.vacant,.vacant,.vacant,.vacant,.vacant,.object (.atom .row),reg .mask,reg m,reg .count,
         .saved 9,.saved 10,.vacant,.saved 12],0⟩
structure Sites where
  back : Nat
  seek : Nat

variable (loc : Sites)
def site : Phase → Flow.Site Frame Nat
  | .back _ => mid loc.back .addr
  | .seek _ => mid loc.seek .addr
  | _ => ⟨0,args.enter 10,0⟩
def dst : Phase → Flow.Target Frame Nat
  | .empty => .done ⟨false,args,0⟩
  | .fresh => .more (mid loc.back .mask)
  | .active => .more (mid loc.seek .start)
  | .back true => .more (mid loc.back .prev)
  | .back false | .seek false => .more (mid loc.seek .next)
  | .seek true => .done ⟨true,#[.vacant,ticket.symbol,.object (.atom .item)],0⟩
def remaining (t : Pass K) : Phase → Nat
  | .back _ => t.i-t.x.cut+t.x.hit.1+1
  | .seek _ => t.x.index-t.i+1
  | _ => 1+t.x.units
variable (K) in
def scheme : Flow.Scheme (Input K) Mark Part where
  world := world K
  site := site loc
  result _ w := answer w.val.x
  potential k w := remaining w.val k
  target := dst loc

private def frame (x : Cursor K) (s : Slots) (pc : Nat) (pos : UInt64) : Flow.Site Slots Memory :=
  ⟨pc,#[none,none,none,none,none,some (x.t.storage x.read),word (mask x.t.width),word pos,word x.pending.length.toUInt64,
    s[9]!,s[10]!,none,s[12]!],x.mem⟩
private theorem gap {x : Cursor K} (h : x.live) : x.index-x.rank+1=x.hit.1 := by
  have lo := (Cursor.bounds h).1
  have pos := x.positive
  unfold Cursor.index at *;omega

private theorem backNode {x : Cursor K} (h : x.live) (e : x.start=none) (a : x.cut≤i) (b : i<x.t.width) (s) :
    let g := (scheme K loc).invariant
    let n := back h e a b s
    g.policy n=x.policy ∧ g.result n=answer x ∧ g.state n=frame x s loc.back i.toUInt64 ∧
      g.potential n=i-x.cut+x.hit.1+1 := ⟨rfl,rfl,rfl,rfl⟩
private theorem seekNode {x : Cursor K} (h : x.live) (a : x.rank≤i) (b : i≤x.index) (s) :
    let g := (scheme K loc).invariant
    let n := seek h a b s
    g.policy n=x.policy ∧ g.result n=answer x ∧ g.state n=frame x s loc.seek (x.place i).toUInt64 ∧
      g.potential n=x.index-i+1 := ⟨rfl,rfl,rfl,rfl⟩
private def progress (w : Input K k) (s : Slots) :=
  (scheme K loc).invariant.progress ⟨k,w⟩ 0 ((dst loc k).destination true (world K k w) s)

private theorem backStep (w : Input K (.back b)) (s : Slots) : progress loc w s := by
  let x := w.val.x
  let i := w.val.i
  have h := w.property
  have hit : x.live := h.1
  have first : x.start=none := h.2.1
  have lo : x.cut≤i := h.2.2.1
  have hi : i<x.t.width := h.2.2.2.1
  have check : decide (x.cut<i)=b := h.2.2.2.2
  cases b
  · have eq : i=x.cut := by have := of_decide_eq_false check;omega
    refine ⟨seek hit (Nat.le_refl _) (Cursor.bounds hit).1 s,rfl,rfl,?_,?_⟩
    · change frame x s loc.seek (x.place x.rank).toUInt64=frame x s loc.seek (next x.t.width i).toUInt64
      have start : x.rank=1 := by rw [Cursor.rank,first];rfl
      have cut : x.place 0=x.cut := by simp [Cursor.place,after,(Cursor.cutOK hit).1]
      rw [start,eq,←cut,Cursor.forward hit (Nat.zero_le _)]
    · change 1+(x.index-x.rank+1)≤i-x.cut+x.hit.1+1
      rw [gap hit];omega
  · have more := of_decide_eq_true check
    have a : x.cut≤i-1 := by omega
    have b : i-1<x.t.width := by omega
    obtain ⟨p,r,f,c⟩ := backNode loc hit first a b s
    refine ⟨back hit first a b s,p,r,f,?_⟩
    rw [c];change 1+(i-1-x.cut+x.hit.1+1)≤i-x.cut+x.hit.1+1;omega

private theorem seekStep (w : Input K (.seek b)) (s : Slots) : progress loc w s := by
  let x := w.val.x
  let i := w.val.i
  have h := w.property
  have hit : x.live := h.1
  have lo : x.rank≤i := h.2.1
  have hi : i≤x.index := h.2.2.1
  have check : decide (i=x.index)=b := h.2.2.2
  cases b
  · have more := of_decide_eq_false check
    have a : x.rank≤i+1 := by omega
    have b : i+1≤x.index := by omega
    obtain ⟨p,r,f,c⟩ := seekNode loc hit a b s
    refine ⟨seek hit a b s,p,r,?_,?_⟩
    · rw [f];change frame x s loc.seek (x.place (i+1)).toUInt64=frame x s loc.seek (next x.t.width (x.place i)).toUInt64
      rw [Cursor.forward hit hi]
    · change 1+(x.index-(i+1)+1)≤x.index-i+1;omega
  · have same : x.slot=x.place i := by rw [Cursor.slot,of_decide_eq_true check]
    refine ⟨?_,Nat.le_add_left ..⟩
    change answer x=_
    simp only [answer,spec,hit,if_true,Cursor.ticket,same];rfl

theorem sound : (scheme K loc).soundFor true := by
  intro k w s
  let x := w.val.x
  have h : claim w.val k := w.property
  cases k with
  | empty =>
    have no : x.live=false := Bool.eq_false_iff.mpr h
    refine ⟨?_,Nat.le_add_right ..⟩
    change answer x=_;simp only [answer,spec,no];rfl
  | fresh =>
    have first : x.start=none := h.2
    have hit : x.live := h.1
    have cut := (Cursor.cutOK hit).1
    refine ⟨back (i:=x.t.width-1) hit first (by omega) (by omega) s,rfl,rfl,?_,?_⟩
    · change frame x s loc.back (x.t.width-1).toUInt64=frame x s loc.back (mask x.t.width)
      rw [Cursor.border hit]
    · change 1+(x.t.width-1-x.cut+x.hit.1+1)≤1+x.units
      simp [Cursor.units,hit,first];omega
  | active =>
    have active : x.start.isSome := h.2
    have hit : x.live := h.1
    refine ⟨seek hit (Nat.le_refl _) (Cursor.bounds hit).1 s,rfl,rfl,?_,?_⟩
    · change frame x s loc.seek (x.place x.rank).toUInt64=frame x s loc.seek x.begin_.toUInt64
      rw [Cursor.begin_,if_pos active]
    · change 1+(x.index-x.rank+1)≤1+x.units
      rw [gap hit];simp [Cursor.units,hit,active]
  | back _ => exact backStep loc w s
  | seek _ => exact seekStep loc w s
end Vive.Core.Reference.Library.WordMap.Filter.Walk
