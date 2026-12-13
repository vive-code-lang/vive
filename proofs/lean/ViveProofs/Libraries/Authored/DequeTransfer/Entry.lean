-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeTransfer.Body

namespace ViveProofs.Libraries.Authored.DequeTransfer.Loop
open Vive.Core Reference Library WordDeque
variable (g : Kernel p q) (r : Run)
def open_ (scap dcap src dst : Option Value) := r.args ++ #[scap,dcap,src,dst,none]
def cursor (src dst : UInt64) := open_ r (word r.src.cap.toUInt64) (word r.dst.cap.toUInt64) (word src) (word dst)
def fuel (n : Nat) := 15+7*n

-- Reduce each fixed return mapping once as list updates.
scoped macro "restoreDeque" : tactic => `(tactic|
  (apply Array.toList_inj.mp
   simp only [moveArgs,restoreArgs,List.zipIdx_cons,List.zipIdx_nil,List.foldl_cons,List.foldl_nil,
     Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds]
   rfl))

private theorem sendSrc (a b) : ([7,5].map fun i => (cursor r a b)[i]!).toArray =
    #[word a,word r.src.cap.toUInt64] := rfl
private theorem sendDst (a b) : ([8,6].map fun i => (cursor r a b)[i]!).toArray =
    #[word b,word r.dst.cap.toUInt64] := rfl
private theorem recvSrc (a b c) : restoreArgs (moveArgs (cursor r a b) [7,5]) [7,5]
    #[word c,word r.src.cap.toUInt64] = cursor r c b := by restoreDeque
private theorem recvDst (a b c) : restoreArgs (moveArgs (cursor r a b) [8,6]) [8,6]
    #[word c,word r.dst.cap.toUInt64] = cursor r a c := by restoreDeque

include g in
private theorem counted :
    Returns p pol (3+7*r.count) ⟨q,6,cursor r (r.from_ 0).toUInt64 (r.to_ 0).toUInt64⟩ m true r.output m := by
  let before := cursor r (r.from_ 0).toUInt64 (r.to_ 0).toUInt64
  have set_ : runOp pol before m (.set 9 (.reg 4))=.ok ⟨true,state r 0,m⟩ := by
    unfold state bank;rw [r.first,r.empty];rfl
  have cmp : runOp pol (state r 0) m (.cmp .lt (.lit 0) (.reg 4))=.ok ⟨decide (0<r.count),state r 0,m⟩ := by
    change Except.ok (Effect.mk (IR.Cmp.lt.eval (0:Nat).toUInt64 r.count.toUInt64) _ _)=_
    rw [cmp_lt (by decide) r.fits]
  have switch_ : (if decide (0<r.count) then 8 else 15)=pc r 0 := by
    simp only [pc,decide_eq_true_eq];split <;> split <;> omega
  have rest := loop (pol:=pol) (m:=m) g r 0 (by omega)
  simp only [Nat.sub_zero,←switch_] at rest
  rw [show 3+7*r.count=(1+7*r.count)+2 by omega]
  exact rest.before ((step (g.body.site 6) set_).trans (step (g.body.site 7) cmp))

include g in
private theorem positioned :
    Returns p pol (11+7*r.count) ⟨q,4,cursor r r.first_.toUInt64 r.end_.toUInt64⟩ m true r.output m := by
  let orig := cursor r r.first_.toUInt64 r.end_.toUInt64
  let src := cursor r (r.from_ 0).toUInt64 r.end_.toUInt64
  let dst := cursor r (r.from_ 0).toUInt64 (r.to_ 0).toUInt64
  have wrapped (x n) : Returns p pol 3 (Machine.frame g.wrap.proc #[word x,word n]) m
      true #[word (DequeRead.wrapped x n),word n] m :=
    ⟨_,DequeRead.wrap_exec g.wrap.cert.down.same g.wrap.cert.down.vacant x n,rfl⟩
  have a := wrapped r.first_.toUInt64 r.src.cap.toUInt64
  have b := wrapped r.end_.toUInt64 r.dst.cap.toUInt64
  rw [r.wrap_src] at a
  rw [r.wrap_dst] at b
  have both := g.wrap.call (s:=src) (ready:=dst) (g.body.site 5)
    (sendDst r _ _) b (Nat.le_refl _) (recvDst r _ _ _) (counted g r)
  rw [show 11+7*r.count=3+1+(3+1+(3+7*r.count)) by omega]
  exact g.wrap.call (s:=orig) (ready:=src) (g.body.site 4) (sendSrc r _ _) a (Nat.le_refl _) (recvSrc r _ _ _) both

include g in
theorem executes : Returns p pol (fuel r.count) (Machine.frame q r.args) m true r.output m := by
  let s := word r.src.cap.toUInt64
  let d := word r.dst.cap.toUInt64
  let f := open_ r none none none none
  let a := open_ r s none none none
  let b := open_ r s d none none
  let c := open_ r s d (word r.first_.toUInt64) none
  let final := cursor r r.first_.toUInt64 r.end_.toUInt64
  have sc : runOp pol f m (.scap 5 0)=.ok ⟨true,a,m⟩ := Image.Holds.capacity (s:=r.src.image) (.inl rfl)
  have dc : runOp pol a m (.scap 6 2)=.ok ⟨true,b,m⟩ := Image.Holds.capacity (s:=r.dst.image) (.inl rfl)
  have from_ : runOp pol b m (.set 7 (.reg 1))=.ok ⟨true,c,m⟩ := rfl
  have to_ : runOp pol c m (.set 8 (.reg 3))=.ok ⟨true,final,m⟩ := rfl
  rw [Machine.frame,entry_vacant_locals g.body.vacant,fuel,show 15+7*r.count=(11+7*r.count)+4 by omega]
  exact (positioned g r).before ((step (g.body.site 0) sc).trans ((step (g.body.site 1) dc).trans
    ((step (g.body.site 2) from_).trans (step (g.body.site 3) to_))))
end ViveProofs.Libraries.Authored.DequeTransfer.Loop
