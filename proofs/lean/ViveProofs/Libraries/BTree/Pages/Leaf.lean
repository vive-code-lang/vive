-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Transfer

namespace ViveProofs.Libraries.BTree.Pages.Leaf

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
open WordCopy (Copied subtract)

def code (name : String) : List Instr :=
  [.step (.load 5 0 (.reg 1)) 1 12,
   .step (.bin .sub 4 (.reg 5) (.lit 1)) 2 2,
   .step (.bin .add 7 (.reg 1) (.lit 1)) 3 3,
   .step (.bin .add 6 (.reg 7) (.reg 2)) 4 4,
   .step (.load 8 0 (.reg 6)) 5 12,
   .step (.cmp .eq (.reg 2) (.reg 4)) 9 6,
   .step (.bin .add 9 (.reg 6) (.lit 1)) 7 7,
   .step (.bin .sub 10 (.reg 4) (.reg 2)) 8 8,
   .step (.call name [] [0, 9, 6, 10] []) 9 12,
   .step (.store 0 (.reg 1) (.reg 4)) 10 12,
   .step (.set 3 (.reg 8)) 11 11,
   .ret true,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Uses p q code 7
def inspect (p : Checked) (q : CheckedProc) := Pages.inspect p q code 7 8
def args (w : Indices) (a i : Nat) : Slots := #[w.slot,reg a,reg i,none]

structure Erased (w u : Indices) (a i count : Nat) extends Indices.Same w u where
  header : u.map a = count-1
  key : ∀ j, j < count-1 → u.map (a+1+j) = w.map (a+1+(if j < i then j else j+1))
  kept : ∀ j, j < a ∨ a+count ≤ j → u.map j = w.map j

private theorem erased (move : Copied w v (a+1+i+1) (a+1+i) 0 (count-1-i))
    (at_ : a < w.size) (low : i < count) (bound : count < UInt64.size) :
    Erased w (v.write a (count-1)) a i count := by
  have := move.size
  refine ⟨⟨move.id_,Indices.size_write.trans move.size⟩,v.at_write (by omega) (by omega),?_,?_⟩
  · intro j here
    rw [v.kept (by omega)]
    split
    · exact move.outside _ (by unfold WordCopy.region;omega)
    have h := move.entry (j-i) (by omega) (by omega)
    simpa only [show a+1+i+(j-i) = a+1+j by omega,show a+1+i+1+(j-i) = a+1+(j+1) by omega] using h
  intro j far
  exact (v.kept (by omega)).trans (move.outside _ (by unfold WordCopy.region;omega))

def post (w : Indices) (a i : Nat) (m : Memory) : Post := fun b ys after =>
  ∃ u, b = true ∧ ys = fields u a i (w.map (a+1+i)) ∧ after = m ∧ Erased w u a i (w.map a)

private def ready (w v : Indices) (a i : Nat) (s : Bank) :=
  ((((s.set 0 v.slot).set 1 (reg a)).set 2 (reg i)).set 4 (reg (w.map a-1))).set 8 (reg (w.map (a+1+i)))

private theorem finish (g : Layout p q) {w : Indices} (width : w.size < UInt64.size) (room : a < w.size) (low : i < w.map a)
    (move : Copied w v (a+1+i+1) (a+1+i) 0 (w.map a-1-i)) :
    ∀ s, At p pol q 11 9 m (ready w v a i s) (post w a i m) := by
  have := move.size
  intro s
  refine Indices.store (g.body.site 9) v (i:=a) (j:=w.map a-1) rfl rfl rfl (by omega) (by omega) ?_
  refine At.write (g.body.site 10) 3 (w.map (a+1+i)).toUInt64 rfl ?_
  exact At.finish (g.body.site 11) (fields (v.write a (w.map a-1)) a i (w.map (a+1+i))) rfl
    ⟨_,rfl,rfl,rfl,erased move room low (w.sized a)⟩

theorem worker (g : Layout p q) {w : Indices} (width : w.size < UInt64.size) (room : a+1+w.map a ≤ w.size) (low : i < w.map a) :
    Produces p pol (Machine.frame q (args w a i)) m (post w a i m) := by
  have base : a < w.size := by omega
  have fit : w.map a-1 < UInt64.size := by omega
  refine Produces.start g.body (n:=11) (s:=((Bank.empty.set 0 w.slot).set 1 (reg a)).set 2 (reg i)) ?_ rfl
  refine Indices.load (g.body.site 0) w (i:=a) rfl rfl base (by omega) ?_
  refine At.bin (g.body.site 1) (subtract (show 1 ≤ w.map a by omega)) rfl ?_
  refine At.bin (g.body.site 2) (add a 1) rfl ?_
  refine At.bin (g.body.site 3) (add (a+1) i) rfl ?_
  refine Indices.load (g.body.site 4) w (i:=a+1+i) rfl rfl (by omega) (by omega) ?_
  refine Resident.testEq (g.body.site 5) (i:=i) rfl rfl (by omega) fit ?_ ?_
  · intro last
    have move : Copied w w (a+1+i+1) (a+1+i) 0 (w.map a-1-i) := by
      rw [show w.map a-1-i=0 by omega]
      exact .empty _
    exact At.rebase (finish g width base low move) rfl
  intro _
  refine At.bin (g.body.site 6) (add (a+1+i) 1) rfl ?_
  refine At.bin (g.body.site 7) (subtract (show i ≤ w.map a-1 by omega)) rfl ?_
  refine copy g.cp g.proof (g.body.site 8) (src:=a+1+i+1) (dst:=a+1+i) (n:=w.map a-1-i) width
    (by unfold WordCopy.fits;omega) rfl (fun _ => restore_set rfl) ?_
  intro v move
  exact At.rebase (finish g width base low move) rfl

end ViveProofs.Libraries.BTree.Pages.Leaf
