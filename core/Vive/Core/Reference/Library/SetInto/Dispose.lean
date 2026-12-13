-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetInto.Finish

/-! Closing a drain releases each unvisited key in physical order
    and recovers the same two allocations as an empty finish. -/
namespace Vive.Core.Reference.Library.SetInto
open Adapter
def Drain.next (x : Drain) : Drain :=
  {x with r:={x.r.advance with mem:=Reference.release x.r.item x.r.mem}
          capacity:=by
            have n : x.r.hit.1≤x.r.rest.length := SetScan.bounded x.r.rest
            have := x.capacity
            simp only [Request.advance,List.length_drop];omega}
def Drain.units (x : Drain) := x.d.cap+x.r.len+x.r.rest.length
def Drain.final (x : Drain) := Sparse.dispose x.r.rest x.r.mem
def Drain.close (x : Drain) : Call :=
  ⟨x.args,x.r.mem,x.r.policy,x.units,true,#[none,some x.owner],x.final⟩
theorem Drain.dispose (x : Drain) (live : x.r.live) : x.final=x.next.final := by
  unfold final Sparse.dispose
  rw [x.r.suffix live];rfl
theorem Drain.spend (x : Drain) (live : x.r.live) : x.next.units+1+x.r.units=x.units := by
  have l := x.r.step live
  have n : x.r.hit.1≤x.r.rest.length := SetScan.bounded x.r.rest
  change x.d.cap+x.r.advance.len+(x.r.rest.drop x.r.hit.1).length+1+x.r.units=x.d.cap+x.r.len+x.r.rest.length
  simp only [List.length_drop,Request.units,live,↓reduceIte];omega
theorem Drain.noDrops (x : Drain) (empty : x.r.live=false) : x.final=x.r.mem := by
  have nil : Sparse.items x.r.rest=[] := List.eq_nil_of_length_eq_zero (x.r.vacant empty)
  simp [final,Sparse.dispose,nil]

namespace Close
inductive Item where | before | after | result | key deriving DecidableEq
abbrev Frame := Template Unit Item
def args : Frame := #[.object .before,.vacant]
def out : Frame := #[.vacant,.object .result]
def yielded : Frame := #[.object .after,.object .key]
def context (x : Drain) : Env Unit Item where
  scalar _ := 0
  object
    | .before => x.r.drain | .after => x.next.r.drain | .result => x.owner | .key => x.r.item
  policy := x.r.policy
  memory
    | 1 => x.next.r.mem | 2 => x.final | _ => x.r.mem
  units := x.units
def active (x : Drain) := x.r.live
abbrev Input b := Sample active b
def node (x : Drain) : Sigma Input := ⟨active x,x,rfl⟩
def world (b : Bool) (x : Input b) :=
  {context x.val with units:=if b then x.val.r.units else x.val.d.cap}
def dst : Bool → Flow.Target Frame Nat
  | true => .more ⟨0,#[.object .after,.vacant,.vacant],1⟩
  | false => .done ⟨true,out,0⟩
def answer (x : Drain) : Flow.End Slots Memory := ⟨true,x.close.out,x.final⟩
def scheme : Flow.Scheme Input Unit Item where
  world := world
  site _ := ⟨0,args.enter 1,0⟩
  result _ x := answer x.val
  potential _ x := x.val.units+1
  target := dst

theorem sound : scheme.soundFor true := by
  intro b item s
  let x := item.val
  have h : x.r.live=b := item.property
  change scheme.invariant.progress ⟨b,item⟩ (if b then x.r.units else x.d.cap) ((dst b).destination true (world b item) s)
  cases b
  · refine ⟨?_,by change x.d.cap+1 ≤ x.units+1;unfold Drain.units;omega⟩
    change answer x=⟨true,x.close.out,x.r.mem⟩
    unfold answer;rw [x.noDrops h]
  · have result : answer x.next=answer x := by unfold answer;rw [x.dispose h];rfl
    refine ⟨node x.next,rfl,result,rfl,?_⟩
    change x.r.units+1+(x.next.units+1)≤x.units+1
    have:=x.spend h;omega
end Close
end Vive.Core.Reference.Library.SetInto
