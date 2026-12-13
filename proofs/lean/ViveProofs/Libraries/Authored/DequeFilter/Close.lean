-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeFilter.Body
import Vive.Compiler.Correspondence.Equality

/-! The scanner skips all moves for an intact prefix. Otherwise it
    executes eight instructions per remaining original. -/
namespace ViveProofs.Libraries.Authored.DequeFilter.Loop
open Vive.Core Reference Library

def result (s : Scan) : Slots := #[none,some s.finish.value]
private theorem done (b : Kernel q) (s : Scan) (end_ : ¬(s.active ∧ s.gap)) :
    Returns p pol 3 ⟨q,4,state s 0⟩ m true (result s) m := by
  let t : Slots := #[none,some s.result.value,none,none,some (val s.src),some (val s.dst),word 0,some (val s.ring.cap)]
  have test : runOp pol (state s 0) m (.cmp .eq (.reg 6) (.lit 0))=.ok ⟨true,state s 0,m⟩ := rfl
  have pack : runOp pol (state s 0) m (.pack 1 [2,3])=.ok ⟨true,t,m⟩ := rfl
  refine ⟨t,(step (b.site 4) test).trans ((step (b.site 12) pack).trans (ret (b.site 13))),?_⟩
  rw [result,Scan.finish,dif_neg end_];rfl

private theorem moving (b : Kernel q) (s : Scan) (v : s.Valid) (g : s.gap) :
    Returns p pol (3+8*s.left) ⟨q,4,state s s.left⟩ m true (result s) m := by
  by_cases a : s.active
  · have next := moving (p:=p) (pol:=pol) (m:=m) b s.keep (v.keep a) (s.keeps_gap g)
    have eq : result s=result s.keep := by unfold result;rw [Scan.finish,dif_pos (And.intro a g)]
    have cost : 3+8*s.left=(3+8*s.keep.left)+8 := by have := s.shorter a;omega
    rw [eq,cost]; exact next.before (round b s v a g)
  · have z : s.left=0 := by unfold Scan.active at a;unfold Scan.left;omega
    rw [z]; exact done b s (fun h => a h.1)
termination_by s.left
decreasing_by have := s.shorter a;omega

private theorem route (b : Kernel q) (c : Cursor) :
    Returns p pol (5+8*c.moves) ⟨q,2,state c.toScan c.toScan.left⟩ m true (result c.toScan) m := by
  let s := c.toScan
  have v : s.Valid := c.sound
  have test : runOp pol (state s s.left) m (.cmp .eq (.reg 4) (.reg 5))=
      .ok ⟨decide (s.src=s.dst),state s s.left,m⟩ := by
    change Except.ok (Effect.mk (IR.Cmp.eq.eval s.src.toUInt64 s.dst.toUInt64) _ _)=_
    rw [WordDeque.equals (Scan.bounded _ v.bound) (Scan.bounded _ (Nat.le_trans v.order v.bound))]
  by_cases eq : s.src=s.dst
  · have no : ¬(s.active ∧ s.gap) := fun h => ((v.moving h.1).mpr h.2) eq
    have clear : runOp pol (state s s.left) m (.set 6 (.lit 0))=.ok ⟨true,state s 0,m⟩ := rfl
    simp only [eq,decide_true] at test
    exact ((done b s no).before ((step (b.site 2) test).trans (step (b.site 3) clear))).extend (by omega)
  · have ne : s.seen≠s.written := fun h => eq (congrArg s.ring.bucket h)
    have gap : s.gap := by have := v.order; unfold Scan.gap; omega
    have count : c.moves=s.left := by unfold Cursor.moves;rw [if_pos gap]
    simp only [eq,decide_false] at test
    exact ((moving b s v gap).before (step (b.site 2) test)).extend (by rw [count];omega)

theorem closed (b : Kernel q) (c : Cursor) : c.close.runs p q (7+8*c.moves) := by
  let s := c.toScan
  let raw : Slots := #[some s.role,none,none,none,none,none,none,none]
  let open_ : Slots := #[none,none,some s.table,some (val s.ring.head),some (val s.src),some (val s.dst),some (val s.left),none]
  have unpack : runOp c.policy raw c.mem (.unpack 0 [2,3,4,5,6])=.ok ⟨true,open_,c.mem⟩ := rfl
  have cap : runOp c.policy open_ c.mem (.scap 7 2)=.ok ⟨true,state s s.left,c.mem⟩ := by
    change Except.ok (Effect.mk true (open_.set! 7 (some (val c.cells.size))) _)=_
    rw [c.sound.capacity];rfl
  change Returns p c.policy _ (Machine.frame q #[some s.role,none]) c.mem true (result s) c.mem
  rw [Machine.frame,entry_vacant_locals b.vacant,show 7+8*c.moves=(5+8*c.moves)+2 by omega]
  exact (route b c).before ((step (b.site 0) unpack).trans (step (b.site 1) cap))

def read? (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation Cursor.close p q) := do
  let b ← body? q code 6
  return ⟨⟨7,8⟩,closed b.down⟩
end ViveProofs.Libraries.Authored.DequeFilter.Loop
