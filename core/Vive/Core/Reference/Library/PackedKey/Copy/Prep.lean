-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Copy.Rows

namespace Vive.Core.Reference.Library.PackedKey.Copy
open Adapter

def ends (c : Cursor) (s : Slots) (v : Phase) :=
  scheme.invariant.progress (node c) 0 ((target v).destination true (values c) s)

theorem front (c : Cursor) (s : Slots) (init : c.stage=.enter) : ends c s (route c) := by
  rw [route,init]
  by_cases ok : c.x.valid
  · rw [if_pos ok]
    let d := begin_ c.x s ok .plan (by decide)
    refine ⟨node d,rfl,rfl,?_,?_⟩
    · rw [state]
      let k := if decide (0<c.x.head) then Store.front else .dest
      have selected : c.store k=c.x.front := by
        unfold k
        by_cases has : 0<c.x.head
        · rw [decide_eq_true has];rfl
        · rw [decide_eq_false has]
          change c.x.dest=c.x.front
          rw [Input.front,if_pos (by omega)]
      change Flow.Site.mk 20 ((saved d s).slots (base .here (var .limit) (var .head))) _=
        Flow.Site.mk 20 ((saved c s).slots (base k limit (head c.x.short))) _
      rw [renderBase,renderBase,srcEnd,leading,selected];rfl
    · change 1+(c.x.groups+4)≤potential c;simp only [potential,init];omega
  · rw [if_neg ok]
    constructor
    · change Flow.End.mk (decide c.x.valid) (c.x.args c.x.result) _=Flow.End.mk false ((values c).slots (row .dest)) _
      rw [decide_eq_false ok,Input.result,if_neg ok];rfl
    · change 1≤potential c;simp only [potential,init];omega

theorem segment (c : Cursor) (s : Slots) (init : c.stage=.plan) : ends c s (route c) := by
  have ok := c.valid (by simp [init])
  have zero_ := c.early (by simp [init]) (by simp [init])
  let d := begin_ c.x s ok .setup (by decide)
  rw [route,init]
  refine ⟨node d,rfl,rfl,?_,?_⟩
  · rw [state]
    have eq : site (route d)=⟨34,packed .here (var .read) (var .groups) (var .tail),0⟩ := rfl
    rw [eq,show values d=saved d s from rfl]
    simp only [Flow.Site.eval,show (values c).withSaved s=saved c s from rfl]
    rw [renderPlan,renderPlan,from_,(planned c).1,(planned c).2,
      show c.store .here=d.store .here by change c.x.copy c.j=c.x.copy 0;rw [zero_]]
    rfl
  · change 1+(c.x.groups+3)≤potential c;simp only [potential,init];omega

theorem arranged (c : Cursor) (s : Slots) (init : c.stage=.setup) : ends c s (route c) := by
  have ok := c.valid (by simp [init])
  have zero_ := c.early (by simp [init]) (by simp [init])
  let d := next c.x s ok 0 (Nat.zero_le _)
  let b := decide c.x.shifted
  rw [route,init]
  refine ⟨node d,rfl,rfl,?_,?_⟩
  · rw [state]
    change (loop b (fixed .here) (var .left) j).eval (saved d s)=
      (loop b (ready .here readSlot putSlot amount) (var .left) 0).eval (saved c s)
    rw [renderLoop,renderLoop,renderFixed,renderReady,srcSlot c ok,dstSlot c ok,shifted c ok]
    change runAt c.x (stable s c.x (c.x.copy 0)) b (c.x.left 0) 0=
      runAt c.x (stable s c.x (c.x.copy c.j)) b (c.x.left c.j) 0
    rw [zero_]
  · change 1+(c.x.groups-0+2)≤potential c;simp only [potential,init];omega
end Vive.Core.Reference.Library.PackedKey.Copy
