-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Symbols
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! Empty groups lead to another mask load. A nonempty cache yields
    the first pair and retains precisely the bits for the new suffix. -/
namespace Vive.Core.Reference.Library.MapScan
open Adapter
def Request.token (x : Request) : Value :=
  .record [.word x.group.toUInt64,.word (x.bits x.group),.word x.remaining.toUInt64]
def Request.read (x : Request) (updated : Bool) : Slots :=
  let result := if updated then x.hit else none
  #[some (.reference x.t.owner),some (if result.isSome then x.advance.token else x.token),
    result.map (fun v => .reference v.bucket)]
def Request.lendBucket (x : Request) : Call :=
  ⟨x.read false,x.mem,x.policy,x.groups x.group,x.hit.isSome,x.read true,x.mem⟩
def token (g r l : Mark) : Slot := .object (.tuple [num g,num r,num l])
def current := token .group .ready .left
def advanced := token .finalGroup .finalBits .finalLeft
def frame (it loan : Slot) : Frame := #[table,it,loan]

namespace Walk
structure Cursor extends Request where
  g : Nat
  saved : Slots
def Cursor.next (x : Cursor) (s : Slots) := {x with g:=x.g+64,saved:=s}
structure Active (x : Cursor) : Prop where
  live : x.hit.isSome
  multiple : x.g%64=0
  start : x.start.toNat≤x.g
  near : x.g≤x.pos+64
variable {x : Cursor}
theorem first_ (h : x.g=x.group) (live : x.hit.isSome) : Active x := by
  have := (x.found live).1
  unfold Request.group at h
  exact ⟨live,by omega,by omega,by omega⟩
theorem Active.later (h : Active x) (before : x.g≤x.pos) (s) : Active (x.next s) := by
  obtain ⟨live,aligned,start,_⟩ := h
  exact ⟨live,by change (x.g+64)%64=0;omega,by change x.start.toNat≤x.g+64;omega,
    by change x.g+64≤x.pos+64;omega⟩
inductive Phase where | enter (live : Bool) | refill | found deriving DecidableEq
def phases : List Phase := [.enter false,.enter true,.refill,.found]
theorem covers (k : Phase) : k∈phases := by cases k with
  | enter b => cases b <;> decide
  | refill | found => decide

def claim (x : Cursor) : Phase → Prop
  | .enter b => x.g=x.group ∧ x.hit.isSome=b
  | .refill => Active x ∧ x.g≤x.pos
  | .found => Window x.toRequest x.g
abbrev Input k := {x // claim x k}
def entered (r : Request) : Sigma Input := ⟨.enter r.hit.isSome,⟨r,r.group,#[]⟩,rfl,rfl⟩
def node (x : Cursor) (a : Active x) : Sigma Input :=
  if before : x.g≤x.pos then ⟨.refill,x,a,before⟩ else
    ⟨.found,x,a.live,a.multiple,Nat.lt_of_not_ge before,a.near⟩
def env (x : Cursor) := values x.toRequest x.g x.saved
abbrev world (k) := World.structured (fun x : Input k => env x.val)
def mid (g bits : Mark) : Flow.Site Frame Nat :=
  ⟨5,#[table,.vacant,.vacant,view (.atom .row),reg g,reg bits,reg .left,
       .saved 7,.saved 8,.saved 9,.saved 10,.saved 11],0⟩
def site : Phase → Flow.Site Frame Nat
  | .enter _ => ⟨0,(frame current .vacant).enter 9,0⟩
  | _ => mid .group .ready
def dst : Phase → Flow.Target Frame Nat
  | .enter false => .done ⟨false,frame current .vacant,0⟩
  | .enter true => .more (mid .group .ready)
  | .refill => .more (mid .refill .loaded)
  | .found => .done ⟨true,frame (token .group .finalBits .finalLeft) bucket,0⟩
def answer (x : Cursor) : Flow.End Slots Memory := ⟨x.hit.isSome,x.read true,x.mem⟩
def steps : Phase → Nat | .enter _ => 2 | _ => 1
def scheme : Flow.Scheme Input Mark Part where
  world := world
  site := site
  result _ x := answer x.val
  potential k x := x.val.groups x.val.g + steps k
  target := dst
private theorem policy (h : Active x) : scheme.invariant.policy (node x h)=x.policy := by unfold node; split <;> rfl
private theorem result (h : Active x) : scheme.invariant.result (node x h)=answer x := by unfold node; split <;> rfl
private theorem cost (h : Active x) : scheme.invariant.potential (node x h)=x.groups x.g+1 := by unfold node; split <;> rfl
private theorem state (h : Active x) :
    scheme.invariant.state (node x h)=(mid .group .ready).eval (env x).structured := by unfold node;split <;> rfl

private theorem render (x : Cursor) (s : Slots) (g : Nat) (u v : Mark)
    (h : Active {x with g:=g,saved:=s}) (grp : g.toUInt64=(env x).scalar u) (bits : x.bits g=(env x).scalar v) :
    scheme.invariant.state (node _ h) = (mid u v).eval ((env x).structured.withSaved s) := by
  rw [state]
  simp only [Flow.Site.eval,mid,Env.slots,List.map_toArray,List.map_cons,List.map_nil,Env.value,reg,Env.number,
    env,values,Env.structured,Env.withSaved,table,view,num,Payload.value,grp,bits]
  rfl
private theorem spend (h : claim x .refill) : x.groups (x.g+64)+1=x.groups x.g := by
  unfold Request.groups
  rw [if_pos h.1.live,if_pos h.1.live]
  have := h.2; omega

theorem sound : scheme.soundFor true := by
  intro k item s
  let x := item.val
  have h : claim x k := item.property
  change scheme.invariant.progress ⟨k,item⟩ 0 ((dst k).destination true (world k item) s)
  cases k with
  | enter b =>
    cases b
    · have miss : x.hit=none := by cases e:x.hit <;> simp_all [claim]
      refine ⟨?_,by change 1 ≤ x.groups x.g+2;omega⟩
      change answer x=⟨false,(env x).structured.slots (frame current .vacant),x.mem⟩
      simp only [answer,Request.read,miss,Request.token,←h.1];rfl
    · let y := {x with saved:=s}
      have ok : Active y := first_ h.1 h.2
      refine ⟨node y ok,policy ok,result ok,render x s x.g .group .ready ok rfl rfl,?_⟩
      rw [cost];change 1+(x.groups x.g+1) ≤ x.groups x.g+2;omega
  | refill =>
    have ok := h.1.later h.2 s
    refine ⟨node _ ok,policy ok,result ok,render x s (x.g+64) .refill .loaded ok rfl rfl,?_⟩
    rw [cost]; change 1+(x.groups (x.g+64)+1) ≤ x.groups x.g+1
    rw [spend h];omega
  | found =>
    have hit : x.hit=some x.pair := by
      have live : x.hit.isSome := h.live
      cases e:x.hit <;> simp_all [Request.pair]
    refine ⟨?_,Nat.le_add_left ..⟩
    change answer x = ⟨true,(env x).structured.slots (frame (token .group .finalBits .finalLeft) bucket),x.mem⟩
    unfold answer Request.read;rw [hit]
    change (⟨true,#[some (.reference x.t.owner),some x.advance.token,some (.reference x.pair.bucket)],x.mem⟩ :
      Flow.End Slots Memory) = _
    unfold Request.token;rw [h.target]
    simp only [env,values,token,frame,Env.structured,Env.slots,List.map_toArray,List.map_cons,List.map_nil,
      Env.value,Payload.value,Env.number,view,num,bucket,table,h.target];rfl
end Walk
end Vive.Core.Reference.Library.MapScan
