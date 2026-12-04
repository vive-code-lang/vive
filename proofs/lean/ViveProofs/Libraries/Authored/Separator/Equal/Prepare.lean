-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Separator.Equal.Code

/-! The entry path opens a prefix of the source for
    forward scanning. A reverse scan addresses the source
    directly. A spent budget restores the iterator. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Splitting.Equal
open Reference Reference.Library
open Collection.Separator

variable {ctx : Context} {b : Bounds} (g : Reader rs ty p q)
local notation "op" => runOp b.source.policy
local notation "m" => b.source.mem
local notation "d" => b.back ctx.other
def first (ctx : Context) (b : Bounds) := ctx.layout b (bit (b.back ctx.other)) none none none
def placed (ctx : Context) (b : Bounds) :=
  let dir := b.back ctx.other
  ctx.layout b (bit dir) (val (b.point dir)) none none
def reserved (ctx : Context) (b : Bounds) :=
  let dir := b.back ctx.other
  ctx.layout b (bit dir) (val (b.point dir)) (last b) none
def begin_ (ctx : Context) (b : Bounds) :=
  let dir := b.back ctx.other
  ctx.work b dir (b.point dir) false
private theorem unbox : op (ctx.start b) m (.unpack 1 [8])=.ok ⟨true,ctx.bounds b,m⟩ := rfl
private theorem unpack : op (ctx.bounds b) m (.unpack 8 clone)=.ok ⟨true,ctx.begin_ b,m⟩ := by
  simp [runOp,liveAt,clone,fields,Context.start,Context.begin_,Context.bounds,Context.wrapped,Context.called,
    Context.shell,Context.emit,Context.work,Context.layout,Context.slots,Bounds.role,Bounds.token,Scan.role,
    Array.set!_eq_setIfInBounds,List.mapM,List.mapM.loop,bit,val,Reference.Library.word,bind,Except.bind,pure,Except.pure] <;> rfl
private theorem available : op (ctx.begin_ b) m (.cmp .eq (.reg 11) (.lit 0))=.ok ⟨decide (b.left=0),ctx.begin_ b,m⟩ := by
  have eq : (b.left.toUInt64==0)=decide (b.left=0) := by
    apply Bool.eq_iff_iff.mpr; simp [←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' b.room]
  rw [←eq];rfl
private theorem reverse :
    op (ctx.begin_ b) m (.bin .xor 14 (.reg 12) (.reg 3))=.ok ⟨true,first ctx b,m⟩ := by
  have both (x y : Bool) : IR.Bin.xor.eval (flag x).toUInt64 (flag y).toUInt64=(flag (x^^y)).toUInt64 := by cases x <;> cases y <;> decide
  have eq : IR.Bin.xor.eval (flag b.reverse).toUInt64 (flag ctx.other).toUInt64=(flag d).toUInt64 := both ..
  unfold first bit val;rw [←eq];rfl
private theorem start :
    op (first ctx b) m (.select .eq 15 (.reg 14) (.lit 0) (.reg 9) (.reg 10))=.ok ⟨true,placed ctx b,m⟩ := by
  unfold placed first
  generalize b.back ctx.other=x
  cases x <;>rfl
private theorem cap :
    op (placed ctx b) m (.select .eq 16 (.reg 11) (.lit 1) (.reg 13) (.lit 0))=.ok ⟨true,reserved ctx b,m⟩ := by
  have eq : (b.left.toUInt64==1)=decide (b.left=1) := by
    apply Bool.eq_iff_iff.mpr; simp [←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' b.room]
  have a : readArg (placed ctx b) (.reg 11)=.ok b.left.toUInt64 := rfl
  have z : readArg (placed ctx b) (.lit 1)=.ok 1 := rfl
  simp only [runOp,a,z,IR.Cmp.eval,eq,bind,Except.bind,pure,Except.pure]
  by_cases h : b.left=1 <;> simp [h,reserved,last,Bounds.last] <;> rfl
private theorem fresh : op (reserved ctx b) m (.set 17 (.lit 0))=.ok ⟨true,begin_ ctx b,m⟩ := rfl
private theorem last_ :
    op (begin_ ctx b) m (.cmp .eq (.reg 16) (.lit 1))=.ok ⟨decide b.last,begin_ ctx b,m⟩ := by
  have eq (v : Bool) : ((flag v).toUInt64==1)=v := by cases v <;>rfl
  conv => rhs; arg 1;arg 1;rw [←eq (decide b.last)]
  rfl
private theorem back : op (begin_ ctx b) m (.cmp .eq (.reg 14) (.lit 0))=.ok ⟨!d,begin_ ctx b,m⟩ := by
  unfold begin_;generalize b.back ctx.other=x;cases x <;>rfl
private theorem tail : op (begin_ ctx b) m (.endLoans [7])=.ok ⟨true,begin_ ctx b,m⟩ := rfl
private theorem finish_ : op (ctx.begin_ b) m (.endLoans [7])=.ok ⟨true,ctx.begin_ b,m⟩ := rfl
private theorem box : op (ctx.begin_ b) m (.pack 8 clone)=.ok ⟨true,ctx.bounds b,m⟩ := by
  simp [runOp,liveAt,clone,fields,Context.start,Context.begin_,Context.bounds,Context.wrapped,Context.called,
    Context.shell,Context.emit,Context.work,Context.layout,Context.slots,Bounds.role,Bounds.token,Scan.role,
    Array.set!_eq_setIfInBounds,List.mapM,List.mapM.loop,bit,val,Reference.Library.word,bind,Except.bind,pure,Except.pure] <;> rfl
private theorem orig : op (ctx.bounds b) m (.pack 1 [8])=.ok ⟨true,ctx.start b,m⟩ := rfl
include g
theorem declined (h : ¬b.active) : runAt p q b 0 (ctx.start b) false (ctx.input b) := by
  have t := available (ctx:=ctx) (b:=b)
  rw [decide_eq_true (Nat.eq_zero_of_not_pos h)] at t
  refine ⟨8,ctx.start b,?_,rfl⟩
  change run _ _ _ _ _ _ _=_
  rw [step (g.body.site 0) unbox,if_pos rfl,step (g.body.site 1) unpack,if_pos rfl,step (g.body.site 2) t,if_pos rfl,
    step (g.body.site 36) finish_,if_pos rfl,jump (g.body.site 37),step (g.body.site 33) box,if_pos rfl,
    step (g.body.site 34) orig,if_pos rfl]
  exact ret (g.body.site 35)
theorem setup (h : b.active) : link p q b 0 (ctx.start b) (if b.last then 38 else 8) (begin_ ctx b) := by
  have t := available (ctx:=ctx) (b:=b)
  rw [decide_eq_false (Nat.ne_of_gt h)] at t
  refine ⟨8,fun _=>?_⟩
  rw [step (g.body.site 0) unbox,if_pos rfl,step (g.body.site 1) unpack,if_pos rfl,step (g.body.site 2) t,if_neg (by decide),
    step (g.body.site 3) reverse,if_pos rfl,step (g.body.site 4) start,if_pos rfl,step (g.body.site 5) cap,if_pos rfl,
    step (g.body.site 6) fresh,if_pos rfl,step (g.body.site 7) last_]
  simp only [decide_eq_true_eq]
theorem whole : link p q b 38 (begin_ ctx b) 26 (begin_ ctx b) :=
  ⟨2,fun _=>(step (g.body.site 38) tail).trans (jump (g.body.site 39))⟩
theorem choose : link p q b 8 (begin_ ctx b) (if d then 19 else 9) (begin_ ctx b) := by
  have t := back (ctx:=ctx) (b:=b)
  cases rev : b.back ctx.other
  · rw [rev] at t
    exact ⟨3,fun _=>(step (g.body.site 8) t).trans ((step (g.body.site 40) tail).trans (jump (g.body.site 41)))⟩
  · rw [rev] at t
    change link _ _ _ _ _ 19 _
    exact ⟨1,fun _=>step (g.body.site 8) t⟩
end Splitting.Equal

end ViveProofs.Libraries.Authored
