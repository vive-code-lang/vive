-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Export.Frames

namespace Vive.Core.Reference.Library.PackedKey.Export
open Adapter

private def ends (r : Given k) (s : Slots) (t : Flow.Target (Template F Part) Nat) :=
  scheme.invariant.progress ⟨k,r⟩ 0 (t.destination true (values r.val) s)
private theorem done (r : Given k) (s) (ok : decide r.val.x.valid=b)
    (out : r.val.x.result=r.val.x.after (8*r.val.i+m)) : ends r s (.done ⟨b,row,m⟩) := by
  constructor
  · change Flow.End.mk (decide r.val.x.valid) r.val.x.args r.val.x.result=_
    rw [ok,out];rfl
  · change 1 ≤ if r.val.start then r.val.x.groups+2 else r.val.x.groups-r.val.i+1
    split <;>omega

private theorem begin_ (r : Given (.enter true true)) (s) : ends r s (.more (mid 0 0)) := by
  obtain ⟨init,size_,room⟩ := entry r
  have ok : r.val.x.valid := ⟨of_decide_eq_true size_,of_decide_eq_true room⟩
  let c := next r.val s ok 0 (Nat.zero_le _)
  refine ⟨node c,rfl,rfl,?_,?_⟩
  · change scheme.invariant.state (node c)=(mid 0 0).eval ((values r.val).withSaved s)
    rw [progress c rfl,renderAt,render,r.val.initial init];rfl
  · change 1+(r.val.x.groups-0+1) ≤ if r.val.start then r.val.x.groups+2 else _
    rw [if_pos init];omega

private theorem decline (r : Given (.enter sz room)) (s) (h : (sz && room)=false) :
    ends r s (.done ⟨false,row,0⟩) := by
  obtain ⟨init,a,b⟩ := entry r
  have no : ¬r.val.x.valid := by
    intro yes
    have sz_ := a.symm.trans (decide_eq_true yes.1)
    have room_ := b.symm.trans (decide_eq_true yes.2)
    rw [sz_,room_] at h;contradiction
  apply done r s (decide_eq_false no)
  rw [r.val.initial init,Request.result,if_neg no]
  exact r.val.x.zero.symm

private theorem more (r : Given .full) (s) : ends r s (.more (mid (i+1) 8)) := by
  obtain ⟨go,lt⟩ := full r
  let c := next r.val s (r.val.go go) (r.val.i+1) lt
  refine ⟨node c,rfl,rfl,?_,?_⟩
  · have inc : eval r.val (i+1)=(r.val.i+1).toUInt64 := (UInt64.ofNat_add ..).symm
    change scheme.invariant.state (node c)=(mid (i+1) 8).eval ((values r.val).withSaved s)
    rw [progress c rfl,renderAt,render,inc,show 8*r.val.i+8=8*(r.val.i+1) by omega];rfl
  · change 1+(r.val.x.groups-(r.val.i+1)+1) ≤ if r.val.start then _ else r.val.x.groups-r.val.i+1
    simp [go];omega

private theorem finish (r : Given (.tail t)) (s) : ends r s (.done ⟨true,row,t.val⟩) := by
  obtain ⟨go,eq,size_⟩ := last r
  have yes := r.val.go go
  apply done r s (decide_eq_true yes)
  rw [Request.result,if_pos yes,eq,←size_]
  rw [show 8*r.val.x.groups+r.val.x.tail=r.val.x.n by unfold Request.groups Request.tail;omega]

theorem sound : scheme.soundFor true := by
  intro k r s
  change ends r s (target k)
  cases k with
  | enter sz room=>cases sz <;>cases room <;>first | exact begin_ r s | exact decline r s rfl
  | full=>exact more r s
  | tail t=>exact finish r s
end Vive.Core.Reference.Library.PackedKey.Export
