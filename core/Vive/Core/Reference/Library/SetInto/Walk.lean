-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetInto.Slots
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! On a live step every vacancy before the first resident consumes
    one unit of the prefix budget. The worker takes that resident once. -/
namespace Vive.Core.Reference.Library.SetInto.Walk
open Adapter
structure Cursor extends Request where
  offset : Nat
  saved : Slots
inductive Phase where | enter (live : Bool) | hole | found deriving DecidableEq
def phases : List Phase := [.enter true,.enter false,.hole,.found]
theorem covers (k : Phase) : k∈phases := by cases k with
  | enter b => cases b <;> decide
  | hole | found => decide
def claim (x : Cursor) : Phase → Prop
  | .enter b => x.live=b ∧ x.offset=0
  | .hole => x.live ∧ x.offset<x.gap
  | .found => x.live ∧ x.offset=x.gap
abbrev Input k := {x // claim x k}
def entered (x : Request) : Sigma Input := ⟨.enter x.live,⟨x,0,#[]⟩,rfl,rfl⟩
def node (x : Cursor) (live : x.live) (bound : x.offset≤x.gap) : Sigma Input :=
  if h : x.offset<x.gap then ⟨.hole,x,live,h⟩ else ⟨.found,x,live,by omega⟩
def env (x : Cursor) := values x.toRequest x.offset x.saved
abbrev world (k) := World.structured (fun x : Input k => env x.val)
variable (pc : Nat)
def mid (i : Mark) : Flow.Site Frame Nat :=
  ⟨pc,#[.vacant,.vacant,obj .row,reg i,reg .len,.saved 5],0⟩
def site : Phase → Flow.Site Frame Nat
  | .enter _ => ⟨0,(frame current .vacant).enter 4,0⟩
  | _ => mid pc .index
def dst : Phase → Flow.Target Frame Nat
  | .enter false => .done ⟨false,frame current .vacant,0⟩
  | .enter true => .more (mid pc .start)
  | .hole => .more (mid pc .next)
  | .found => .done ⟨true,frame (token .after (num .next)) (obj .key),0⟩
def answer (x : Cursor) : Flow.End Slots Memory := ⟨x.live,(spec .next x.toRequest).out,x.mem⟩
def steps : Phase → Nat | .enter _ => 2 | _ => 1
def scheme : Flow.Scheme Input Mark Part where
  world := world
  site := site pc
  result _ x := answer x.val
  potential k x := x.val.units-x.val.offset+steps k
  target := dst pc
variable {x : Cursor}
private theorem atNode (h b) :
    (scheme pc).invariant.At (node x h b) x.policy (answer x)
      ((mid pc .index).eval (env x).structured) (x.units-x.offset+1) := by
  unfold node; split <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem render (x : Cursor) (s : Slots) (i) (m : Mark) (h b)
    (addr : (x.past+i).toUInt64=(env x).scalar m) :
    (scheme pc).invariant.state (node {x with offset:=i,saved:=s} h b)=(mid pc m).eval ((env x).structured.withSaved s) := by
  rw [(atNode pc h b).state]
  simp only [Flow.Site.eval,mid,Env.slots,List.map_toArray,List.map_cons,List.map_nil,Env.value,reg,Env.number,
    env,values,Env.structured,Env.withSaved,obj,Payload.value,addr]

theorem sound : (scheme pc).soundFor true := by
  intro k item s
  let x := item.val
  have h : claim x k := item.property
  change (scheme pc).invariant.progress ⟨k,item⟩ 0 ((dst pc k).destination true (world k item) s)
  cases k with
  | enter b =>
    cases b
    · refine ⟨?_,by change 1≤x.units-x.offset+2;omega⟩
      change answer x=⟨false,(env x).structured.slots (frame current .vacant),x.mem⟩
      simp only [answer,spec,h.1];rfl
    · let y := {x with offset:=0,saved:=s}
      have live : y.live := h.1
      have bound : y.offset≤y.gap := Nat.zero_le _
      have seen := atNode pc live bound
      refine ⟨node y live bound,seen.policy,seen.result,render pc x s 0 .start live bound rfl,?_⟩
      rw [seen.cost];change 1+(x.units+1) ≤ x.units-x.offset+2
      have:=h.2;omega
  | hole =>
    let y := {x with offset:=x.offset+1,saved:=s}
    have live : y.live := h.1
    have bound : y.offset≤y.gap := h.2
    have seen := atNode pc live bound
    refine ⟨node y live bound,seen.policy,seen.result,render pc x s (x.offset+1) .next live bound rfl,?_⟩
    rw [seen.cost];change 1+(x.units-(x.offset+1)+1) ≤ x.units-x.offset+1
    have := h.2
    simp only [Request.units,h.1,↓reduceIte,(x.pieces h.1).2];omega
  | found =>
    have stop : x.advance.past=x.past+x.offset+1 := by
      change x.past+x.hit.1=_
      rw [(x.pieces h.1).2,h.2];omega
    refine ⟨?_,Nat.le_add_left ..⟩
    change answer x=⟨true,(env x).structured.slots (frame (token .after (num .next)) (obj .key)),x.mem⟩
    simp only [answer,spec,h.1,↓reduceIte,Request.token,stop];rfl
end Vive.Core.Reference.Library.SetInto.Walk
