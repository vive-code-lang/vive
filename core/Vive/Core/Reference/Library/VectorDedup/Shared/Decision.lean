-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Shared.Prefix
import Vive.Core.Reference.Library.VectorDedup.Shared.Walk

/-! The search retains just the current loan for its next comparison. -/
namespace Vive.Core.Reference.Library.VectorDedup.Shared
open Machine

namespace Prefix
variable (g : Certificate p q) (i : Input) (a : State)

def initial (i : Input) (a : State) : Slots := #[some i.ref,some a.policy,none,none,none,none,none]

theorem empty (small : i.items = []) :
    Returns p pol 4 (frame g.seek.proc (i.reply a)) a.memory true (i.reply a (some i.items.length)) a.memory := by
  let s := initial i a
  let out := s.set! 2 (word i.items.length.toUInt64)
  have first : runOp pol s a.memory (.borrowCell 3 0 (.lit 0)) = .ok ⟨false,s,a.memory⟩ := by
    rw [borrow i (j:=0) rfl rfl (by decide),small];rfl
  have len : runOp pol s a.memory (.len 2 0) = .ok ⟨true,out,a.memory⟩ := rfl
  have done_ : Returns p pol 1 ⟨g.seek.proc,2,out⟩ a.memory true (i.reply a (some i.items.length)) a.memory :=
    ⟨out,ret (g.scan.site 2),rfl⟩
  rw [frame,entry_vacant_locals g.scan.vacant]
  exact (((done_.before (step (g.scan.site 1) len)).before (step (g.scan.site 3) first)).before
    (jump (g.scan.site 0)))

theorem start (present : i.items = x::xs)
    (rest : Returns p pol fuel ⟨g.seek.proc,8,entry i a 1 false x⟩ a.memory tag out after) :
    Returns p pol (fuel+4) (frame g.seek.proc (i.reply a)) a.memory tag out after := by
  let s := initial i a
  let t := s.set! 3 (view x)
  have first : runOp pol s a.memory (.borrowCell 3 0 (.lit 0)) = .ok ⟨true,t,a.memory⟩ := by
    rw [borrow i (j:=0) rfl rfl (by decide),present];rfl
  have set_ : runOp pol t a.memory (.set 6 (.lit 1)) = .ok ⟨true,entry i a 1 false x,a.memory⟩ := rfl
  have ready := (rest.before (jump (g.scan.site 5))).before (step (g.scan.site 4) set_)
  rw [frame,entry_vacant_locals g.scan.vacant]
  exact (ready.before (step (g.scan.site 3) first)).before (jump (g.scan.site 0))

theorem exhausted (side : Bool) (present : i.items = kept ++ [x]) :
    Returns p pol 5 ⟨g.seek.proc,pc side,entry i a (kept.length+1) side x⟩ a.memory true
      (i.reply a (some i.items.length)) a.memory := by
  let j := kept.length+1
  let s := entry i a j side x
  let t := local_ i a j side
  let out := t.set! 2 (word i.items.length.toUInt64)
  have miss := lend (a:=a) (pol:=pol) i present side
  have drop_ : runOp pol s a.memory (.drop (prev side)) = .ok ⟨true,t,a.memory⟩ := by
    rw [drop_ref (v:=x) (by cases side <;> rfl)];cases side <;> rfl
  have len : runOp pol t a.memory (.len 2 0) = .ok ⟨true,out,a.memory⟩ := rfl
  have done_ : Returns p pol 1 ⟨g.seek.proc,2,out⟩ a.memory true (i.reply a (some i.items.length)) a.memory :=
    ⟨out,ret (g.scan.site 2),rfl⟩
  have end_ : g.seek.proc.code[pc side-2]? = some (.step (.drop (prev side)) (pc side-1) (pc side-1)) := by
    cases side <;> exact g.scan.site _
  have skip : g.seek.proc.code[pc side-1]? = some (.jump 1) := by cases side <;> exact g.scan.site _
  have finish_ := (done_.before (step (g.scan.site 1) len)).before (jump skip)
  exact (finish_.before (step end_ drop_)).before (step (site g side) miss)

theorem rejected (side : Bool) (x y : Value) (j : Nat) :
    Returns p pol 3 ⟨g.seek.proc,pc side+2,local_ i a j side (view x) (view y)⟩ a.memory false
      (i.reply a) a.memory := by
  let s := local_ i a j side (view x) (view y)
  let t := entry i a j side x
  let out := local_ i a j side
  have later : runOp pol s a.memory (.drop (prev (!side))) = .ok ⟨true,t,a.memory⟩ := by
    rw [drop_ref (v:=y) (by cases side <;> rfl)];cases side <;> rfl
  have earlier : runOp pol t a.memory (.drop (prev side)) = .ok ⟨true,out,a.memory⟩ := by
    rw [drop_ref (v:=x) (by cases side <;> rfl)];cases side <;> rfl
  have one : g.seek.proc.code[pc side+2]? = some (.step (.drop (prev (!side))) (pc side+3) (pc side+3)) := by
    cases side <;> exact g.scan.site _
  have two : g.seek.proc.code[pc side+3]? = some (.step (.drop (prev side)) (pc side+4) (pc side+4)) := by
    cases side <;> exact g.scan.site _
  have end_ : g.seek.proc.code[pc side+4]? = some (.ret false) := by cases side <;> exact g.scan.site _
  exact ⟨out,(step one later).trans ((step two earlier).trans (ret end_)),rfl⟩

variable (side : Bool)

theorem test (x : Value) (v : UInt64) (j : Nat)
    (rest : Returns p pol fuel ⟨g.seek.proc,if v = 0 then pc side+9 else pc side+7,
      local_ i a j side none (view y) (some v)⟩ a.memory ok out after) :
    Returns p pol (fuel+2) ⟨g.seek.proc,pc side+5,local_ i a j side (view x) (view y) (some v)⟩
      a.memory ok out after := by
  let s := local_ i a j side (view x) (view y) (some v)
  let t := local_ i a j side none (view y) (some v)
  have release_ : runOp pol s a.memory (.drop (prev side)) = .ok ⟨true,t,a.memory⟩ := by
    rw [drop_ref (v:=x) (by cases side <;> rfl)];cases side <;> rfl
  have cmp : runOp pol t a.memory (.cmp .eq (.reg 5) (.lit 0)) = .ok ⟨v == 0,t,a.memory⟩ := rfl
  have one : g.seek.proc.code[pc side+5]? = some (.step (.drop (prev side)) (pc side+6) (pc side+6)) := by
    cases side <;> exact g.scan.site _
  have two : g.seek.proc.code[pc side+6]? = some (.step (.cmp .eq (.reg 5) (.lit 0)) (pc side+9) (pc side+7)) := by
    cases side <;> exact g.scan.site _
  have back : Returns p pol fuel ⟨g.seek.proc,if v == 0 then pc side+9 else pc side+7,t⟩ a.memory ok out after := by
    simpa only [beq_iff_eq] using rest
  exact (back.before (step two cmp)).before (step one release_)

theorem matched (x y : Value) (j : Nat) (v : UInt64) (nz : v ≠ 0) :
    Returns p pol 6 ⟨g.seek.proc,pc side+5,local_ i a (j+1) side (view x) (view y) (some v)⟩
      a.memory true (i.reply a (some j)) a.memory := by
  let s := local_ i a (j+1) side none (view y) (some v)
  let t := local_ i a (j+1) side none none (some v)
  let out := t.set! 2 (word j.toUInt64)
  have drop_ : runOp pol s a.memory (.drop (prev (!side))) = .ok ⟨true,t,a.memory⟩ := by
    rw [drop_ref (v:=y) (by cases side <;> rfl)];cases side <;> rfl
  have sub : runOp pol t a.memory (.bin .sub 2 (.reg 6) (.lit 1)) = .ok ⟨true,out,a.memory⟩ := by
    have eq : (j+1).toUInt64-1 = j.toUInt64 := by
      rw [show (j+1).toUInt64 = j.toUInt64+1 from UInt64.ofNat_add j 1,UInt64.add_sub_cancel]
    unfold out;rw [←eq];rfl
  have done_ : Returns p pol 2 ⟨g.seek.proc,34,t⟩ a.memory true (i.reply a (some j)) a.memory :=
    ⟨out,(step (g.scan.site 34) sub).trans (ret (g.scan.site 35)),rfl⟩
  have one : g.seek.proc.code[pc side+7]? = some (.step (.drop (prev (!side))) (pc side+8) (pc side+8)) := by
    cases side <;> exact g.scan.site _
  have two : g.seek.proc.code[pc side+8]? = some (.jump 34) := by cases side <;> exact g.scan.site _
  apply test (fuel:=4) g i a side x v (j+1)
  rw [if_neg nz]
  exact (done_.before (jump two)).before (step one drop_)

theorem different (x : Value) (j : Nat)
    (rest : Returns p pol fuel ⟨g.seek.proc,pc (!side),entry i a (j+1) (!side) y⟩ a.memory ok out after) :
    Returns p pol (fuel+6) ⟨g.seek.proc,pc side+5,local_ i a j side (view x) (view y) (some 0)⟩
      a.memory ok out after := by
  let s := local_ i a j side none (view y) (some 0)
  let t := local_ i a j side none (view y)
  let u := entry i a (j+1) (!side) y
  have drop_ : runOp pol s a.memory (.drop 5) = .ok ⟨true,t,a.memory⟩ := drop_word (v:=0) rfl
  have inc : runOp pol t a.memory (.bin .add 6 (.reg 6) (.lit 1)) = .ok ⟨true,u,a.memory⟩ := by
    unfold u entry local_;rw [show (j+1).toUInt64 = j.toUInt64+1 from UInt64.ofNat_add j 1]
    cases side <;> rfl
  have one : g.seek.proc.code[pc side+9]? = some (.step (.drop 5) (pc side+10) (pc side+10)) := by
    cases side <;> exact g.scan.site _
  have two : g.seek.proc.code[pc side+10]? = some (.step (.bin .add 6 (.reg 6) (.lit 1))
      (pc side+11) (pc side+11)) := by cases side <;> exact g.scan.site _
  have next : Returns p pol (fuel+2) ⟨g.seek.proc,pc side+11,u⟩ a.memory ok out after := by
    cases side
    · exact (rest.before (jump (g.scan.site 19))).extend (by omega)
    · exact (rest.before (jump (g.scan.site 5))).before (jump (g.scan.site 33))
  apply test (fuel:=fuel+4) g i a side x 0 j
  rw [if_pos rfl]
  exact (next.before (step two inc)).before (step one drop_)

end Prefix

end Vive.Core.Reference.Library.VectorDedup.Shared
