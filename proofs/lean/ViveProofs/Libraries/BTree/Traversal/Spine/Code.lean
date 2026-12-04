-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Push
import ViveProofs.Libraries.BTree.Traversal.Size

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Spine

def code (push : String) : List Instr :=
  [.step (.set 6 (.reg 3)) 1 1,
   .step (.cmp .eq (.reg 6) (.lit 0)) 14 2,
   .step (.load 5 0 (.reg 6)) 3 15,
   .step (.cmp .eq (.reg 5) (.lit 0)) 14 4,
   .step (.bin .sub 7 (.reg 5) (.lit 1)) 5 5,
   .step (.select .eq 7 (.reg 4) (.lit 0) (.lit 0) (.reg 7)) 6 6,
   .step (.call push [] [1, 2, 6, 7] []) 7 15,
   .step (.bin .add 8 (.reg 6) (.lit 10)) 8 8,
   .step (.load 6 0 (.reg 8)) 9 15,
   .step (.cmp .eq (.reg 6) (.lit 0)) 14 10,
   .step (.cmp .eq (.reg 4) (.lit 0)) 1 11,
   .step (.bin .add 8 (.reg 8) (.reg 5)) 12 12,
   .step (.load 6 0 (.reg 8)) 13 15,
   .jump 1,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  helper : Target p
  body : Body q (code helper.name) 4
  push : Body helper.proc Push.code 0

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 6
  return ⟨t,(← body? q (code t.name) 4).down,(← body? t.proc Push.code 0).down⟩

def args (g : Region) (root : Nat) (s : Tape) := #[ref g.v.table,s.path.slot,reg s.used,reg root,word g.r]
def base (g : Region) (root : Nat) (s : Tape) (u : Bank) :=
  ((((u.set 0 (ref g.v.table)).set 1 s.path.slot).set 2 (reg s.used)).set 3 (reg root)).put 4 g.r

def state (g : Region) (root a : Nat) (s : Tape) (u : Bank) := (base g root s u).set 6 (reg a)
def node (g : Region) (root : Nat) (t : Node g.v a l h) (s : Tape) (u : Bank) :=
  (state g root a s u).set 5 (reg t.count)

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 9

def Expect (g : Region) (root k : Nat) (before : Tape) (m : Memory) (P : Post) :=
  ∀ t, g.Ready t k → g.Changed before t → P true (args g root t) m

def Route (p : Checked) (pol : RunPolicy) (q : CheckedProc) (g : Region) (root a l h z : Nat) (m : Memory) (P : Post) :=
  ∀ s, g.Ready s (g.rest l h) → (l < h → g.space s z) → Expect g root (g.first l h) s m P → ∀ u,
    PC p pol q 1 m (state g root a s u) P

def Transfer (p : Checked) (pol : RunPolicy) (q : CheckedProc) (g : Region) (root : Nat)
    (t : Node g.v a l h) (z : Nat) (m : Memory) (P : Post) :=
  ∀ s, g.Ready s (g.at_ (t.rank (leading g.r t.count))) → t.count ≠ 0 → g.space s (z-1) →
    Expect g root (g.first l h) s m P → ∀ u, PC p pol q 7 m (node g root t s u) P

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {P : Post}
  {root a l h z : Nat} (w : Layout p q) (g : Region) {t : Node g.v a l h}

include w

theorem done (post : P true (args g root s) m) (u : Bank) : PC p pol q 14 m (base g root s u) P :=
  At.finish (w.body.site 14) (args g root s) rfl post

private theorem descend (s : Tape) (ready : g.Ready s (g.rest l h)) (room : g.space s z) (info : Links t z)
    (toChild : Transfer p pol q g root t z m P) (after : Expect g root (g.first l h) s m P) (nz : t.count ≠ 0) (u : Bank) :
    PC p pol q 4 m (node g root t s u) P := by
  let i := leading g.r t.count
  have low := leading_low t g.r nz
  have links := info.positive t
  obtain ⟨_,push⟩ := Push.worker (m:=m) (pol:=pol) (p:=p) w.push s a i ready.fits (Push.room ready room links)
  let out := s.push a i
  obtain ⟨next,changed⟩ := ready.push t info room low
  have allow_ : g.space out (z-1) := by
    change s.used+2 + 2*(z-1) ≤ g.cap
    unfold Region.space at room
    omega
  have reduced : t.count.toUInt64 - 1 = (t.count-1).toUInt64 := (congrArg (fun n : Nat => n.toUInt64 - 1)
    (show t.count=t.count-1+1 by omega)).trans (dec _)
  refine At.compute (w.body.site 4) 7 reduced rfl ?_
  refine Resident.choose (w.body.site 5) (x:=g.r) (v:=0) (i:=0) (j:=t.count-1) rfl rfl rfl rfl ?_
  refine At.call w.helper (w.body.site 6) (fun u => (u.set 1 out.path.slot).set 2 (reg out.used)) push rfl
    (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) rfl) ?_
  exact At.rebase (toChild out next nz allow_ (fun k h e => after k h (changed.trans e))) rfl

theorem header (info : Links t z) (empty : t.count = 0 → l = h) (toChild : Transfer p pol q g root t z m P) :
    Route p pol q g root a l h z m P := by
  intro s ready room after u
  refine testZero (w.body.site 1) (Nat.lt_trans t.base g.v.words) rfl (fun no => (Nat.ne_of_gt t.addr_ no).elim) (fun _ => ?_)
  refine g.v.load (w.body.site 2) t.base t.header rfl rfl ?_
  refine testZero (w.body.site 3) (Nat.lt_of_le_of_lt t.width (by decide)) rfl ?_ ?_
  · intro zero
    have eq : g.rest l h = g.first l h := by simp [Region.first,Region.rest,first,rest,empty zero]
    exact At.rebase (done w g (after s (eq ▸ ready) .refl)) rfl
  · intro nz
    have := t.inside 0 (Nat.pos_of_ne_zero nz)
    exact descend w g s ready (room (by omega)) info toChild after nz u

end Spine

end Traversal

end ViveProofs.Libraries.BTree
