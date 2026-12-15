-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Pool

namespace ViveProofs.Libraries.BTree.Pages.New

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

def code : List Instr :=
  [.step (.set 4 (.reg 2)) 1 1,
   .step (.cmp .eq (.reg 2) (.lit 0)) 2 9,
   .step (.cmp .le (.reg 1) (.lit 18446744073709551595)) 3 16,
   .step (.bin .add 5 (.reg 1) (.lit 20)) 4 4,
   .step (.len 6 0) 5 5,
   .step (.cmp .le (.reg 5) (.reg 6)) 6 16,
   .step (.set 4 (.reg 1)) 7 7,
   .step (.set 1 (.reg 5)) 8 8,
   .jump 10,
   .step (.load 2 0 (.reg 2)) 10 16,
   .step (.store 0 (.reg 4) (.lit 0)) 11 16,
   .step (.cmp .le (.reg 4) (.lit 18446744073709551605)) 12 16,
   .step (.bin .add 7 (.reg 4) (.lit 10)) 13 13,
   .step (.store 0 (.reg 7) (.lit 0)) 14 16,
   .step (.set 3 (.reg 4)) 15 15,
   .ret true,
   .ret false]

abbrev Layout (q : CheckedProc) := PLift (Body q code 4)
def inspect (q : CheckedProc) := body? q code 4

def args (w : Indices) (s : Supply) : Slots := #[w.slot,reg s.top,reg s.head,none]
def blank (w : Indices) (a : Nat) := (w.write a 0).write (a+10) 0
def output (w : Indices) (s : Supply) (a : Nat) := #[w.slot,reg s.top,reg s.head,reg a]

variable {w : Indices} {s : Supply} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

theorem reset (a : Extent w k) :
    Changed w (blank w k) [k] ∧ (blank w k).map k=0 ∧ (blank w k).map (k+10)=0 := by
  have x : Changed w (w.write k 0) [k] := .write a (by simp) (by omega) (by omega)
  have y : Changed (w.write k 0) (blank w k) [k] := .write (a.moved x.toSame) (by simp) (by omega) (by omega)
  have := a.size
  exact ⟨x.trans y,((w.write k 0).kept (by omega)).trans (w.at_write (by omega) (by decide)),
    (w.write k 0).at_write (by rw [Indices.size_write];omega) (by decide)⟩

def held (w : Indices) (s : Supply) (a : Nat) (b : Bank) :=
  (((b.set 0 w.slot).set 1 (reg s.top)).set 2 (reg s.head)).set 4 (reg a)

private theorem clearPage (g : Layout q) (s : Supply) (valid : Extent w a) (width : w.size < UInt64.size) :
    ∀ b, At p pol q 8 10 m (held w s a b) (Post.exact true (output (blank w a) s a) m) := by
  have := valid.size
  have high : w.size < 18446744073709551616 := width
  intro b
  refine Indices.store (g.down.site 10) w (i:=a) (j:=0) rfl rfl rfl (by omega) (by omega) ?_
  refine Resident.testLE (g.down.site 11) (i:=a) (j:=18446744073709551605) (by omega) (by decide) rfl rfl ?_ (by omega)
  intro _
  refine At.bin (g.down.site 12) (add a 10) rfl ?_
  refine Indices.store (g.down.site 13) (w.write a 0) (i:=a+10) (j:=0)
    rfl rfl rfl (by rw [Indices.size_write];omega) (by omega) ?_
  refine At.write (g.down.site 14) 3 a.toUInt64 rfl ?_
  exact At.finish (g.down.site 15) (output (blank w a) s a) rfl ⟨rfl,rfl,rfl⟩

/-- A recycled page and a fresh page both start as empty leaves.
    Other words in the recycled page may still hold old addresses. -/
theorem worker (g : Layout q) (pool : Pool w xs s) (room : 20*(xs.length+2) ≤ w.size) :
    ∃ cost, Returns p pol cost (Machine.frame q (args w s)) m true (output (blank w s.pick) (s.next w) s.pick) m := by
  have addr := (pool.allocate room).address
  have len := addr.size
  have width := pool.width
  have high : w.size < 18446744073709551616 := width
  have stop := clearPage (p:=p) (pol:=pol) (m:=m) g (s.next w) addr width
  apply Produces.returns
  let base := ((Bank.empty.set 0 w.slot).set 1 (reg s.top)).set 2 (reg s.head)
  refine Produces.start g.down (n:=8) (s:=base) ?_ rfl
  refine At.write (g.down.site 0) 4 s.head.toUInt64 rfl ?_
  refine Resident.testEq (g.down.site 1) (j:=0) rfl rfl pool.head (by decide) ?_ ?_
  · intro fresh
    have choose : s.pick=s.top := if_pos fresh
    refine Resident.testLE (g.down.site 2) (j:=18446744073709551595) pool.top (by decide) rfl rfl ?_ (by omega)
    intro _
    refine At.bin (g.down.site 3) (add s.top 20) rfl ?_
    refine At.write (g.down.site 4) 6 w.size.toUInt64 rfl ?_
    refine Resident.testLE (g.down.site 5) (i:=s.top+20) (by omega) width rfl rfl ?_ (by omega)
    intro _
    refine At.write (g.down.site 6) 4 s.top.toUInt64 rfl ?_
    refine At.write (g.down.site 7) 1 (s.top+20).toUInt64 rfl ?_
    refine At.jump (g.down.site 8) ?_
    refine At.rebase stop ?_
    unfold held Supply.next base
    rw [choose,fresh];rfl
  intro reused
  have choose : s.pick=s.head := if_neg reused
  refine Indices.load (g.down.site 9) w (i:=s.head) rfl rfl (by omega) pool.head ?_
  refine At.rebase stop ?_
  unfold held Supply.next
  rw [choose,if_neg reused];rfl

end ViveProofs.Libraries.BTree.Pages.New
