-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Window.Slots

/-! The loop preserves the answer for the original packet. Its
    potential bounds all transitions by the packet width plus
    one initial and one terminal segment. -/
namespace Vive.Core.Reference.Library.UTF8.Window

open Adapter

private def render (p : Packet) (s : Slots) (u l w : UInt64) : Flow.Site Slots Memory :=
  ⟨8,#[word p.bits,word p.room,word u,none,s[4]!,word l,s[6]!,s[7]!,s[8]!,s[9]!,s[10]!,s[11]!,
       s[12]!,s[13]!,s[14]!,s[15]!,word w,s[17]!],p.mem⟩
private theorem rendered (x : Input k) (s) (u l w) :
    (mid u l w).eval ((world k x).withSaved s) =
      render (cur k x).p s (val (cur k x) u) (val (cur k x) l) (val (cur k x) w) := by
  rw [←num,←num,←num]
  simp only [Flow.Site.eval,mid,render,Env.slots,List.map_toArray,List.map_cons,List.map_nil]
  rfl
private theorem resumed_state (x : Current) (s) :
    scheme.invariant.state (resumed x s) = render x.p s x.used.toUInt64 x.p.limit.toUInt64 x.w :=
  rendered (k := (resumed x s).1) (resumed x s).2 s used stop data
private theorem deliver (x : Input k) (u e) :
    (fin u e).eval (world k x) = outcome (cur k x).p ⟨(val (cur k x) u).toNat,e⟩ := by
  rw [←num]
  simp only [outcome,output]
  have lossless (v : UInt64) : v.toNat.toUInt64 = v := UInt64.ofNat_toNat
  rw [lossless]; cases e <;> rfl

theorem sound : scheme.soundFor true := by
  intro k x s
  change scheme.invariant.progress ⟨k,x⟩ 0 ((dst k.route.out).destination true (world k x) s)
  have h := routeCorrect k x
  cases t : k.route.out with
  | final u e =>
    rw [t] at h
    refine ⟨?_,Nat.le_add_left ..⟩
    change outcome (cur k x).p (cur k x).result = (fin u e).eval (world k x)
    rw [deliver,h]
  | again u l w =>
    rw [t] at h
    obtain ⟨y,p,r,u_,l_,w_,lt⟩ := h
    refine ⟨resumed y s,?_,?_,?_,?_⟩
    · rw [resumed_policy,p]; rfl
    · rw [resumed_out,r,p]; rfl
    · change scheme.invariant.state (resumed y s) = (mid u l w).eval ((world k x).withSaved s)
      rw [resumed_state,rendered,u_,l_,w_,p]
    · rw [resumed_cost]
      change 1+(y.left+1)≤(cur k x).left+(if k.first then 1 else 0)+1
      omega

end Vive.Core.Reference.Library.UTF8.Window
