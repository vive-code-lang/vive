-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Copy.Prep

namespace Vive.Core.Reference.Library.PackedKey.Copy
open Adapter

private theorem advance_ (c : Cursor) (s : Slots) (h : c.stage=.each) : ends c s (route c) := by
  have ok := c.valid (by simp [h])
  let b := decide c.x.shifted
  rw [route,h]
  by_cases lt : c.j<c.x.groups
  · rw [decide_eq_true lt]
    let d:=next c.x s ok (c.j+1) lt
    refine ⟨node d,rfl,rfl,?_,?_⟩
    · rw [state]
      change (loop b (fixed .here) (var .left) j).eval (saved d s)=
        (loop b (fixed .after) (var .right) (j+1)).eval (saved c s)
      have inc : eval c (j+1)=(c.j+1).toUInt64 := (UInt64.ofNat_add ..).symm
      rw [renderLoop,renderLoop,renderFixed,renderFixed,inc];rfl
    · change 1+(c.x.groups-(c.j+1)+2)≤potential c;simp only [potential,h];omega
  · rw [decide_eq_false lt]
    let d:=end_ c.x s ok
    have last : c.j=c.x.groups := by have:=c.bound;omega
    refine ⟨node d,rfl,rfl,?_,?_⟩
    · rw [state]
      have eq : site (route d)=⟨69,fixed .here,0⟩ := rfl
      rw [eq,show values d=saved d s from rfl]
      simp only [Flow.Site.eval,show (values c).withSaved s=saved c s from rfl]
      rw [renderFixed,renderFixed,show c.store .here=d.store .here by change c.x.copy c.j=c.x.copy c.x.groups;rw [last]];rfl
    · change 1+1≤potential c;simp only [potential,h];omega

private theorem finish (c : Cursor) (s : Slots) (h : c.stage=.finish) : ends c s (route c) := by
  have ok:=c.valid (by simp [h])
  let k:=if decide (0<c.x.tail) then Store.result else .here
  have equal : c.store k=c.x.result := by
    rw [Input.result,if_pos ok]
    unfold k
    by_cases has : 0<c.x.tail
    · rw [decide_eq_true has];rfl
    · rw [decide_eq_false has,Input.finish,if_pos (show c.x.tail=0 by omega)]
      change c.x.copy c.j=c.x.copy c.x.groups
      rw [c.last h]
  rw [route,h]
  constructor
  · change Flow.End.mk (decide c.x.valid) (c.x.args c.x.result) _=Flow.End.mk true ((values c).slots (row k)) _
    rw [decide_eq_true ok,renderRow c k (by rw [equal];exact c.x.retained.2.1),equal];rfl
  · change 1≤potential c;simp [potential,h]

theorem sound : scheme.soundFor true := by
  intro k r s
  change ends r.val s k.out
  rw [pick r]
  cases h:r.val.stage with
  | enter=>exact front _ _ h
  | plan=>exact segment _ _ h
  | setup=>exact arranged _ _ h
  | each=>exact advance_ _ _ h
  | finish=>exact finish _ _ h
end Vive.Core.Reference.Library.PackedKey.Copy
