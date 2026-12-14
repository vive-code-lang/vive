-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Push
import ViveProofs.Libraries.BTree.Traversal.Size

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Spine

def code (push : String) : List Instr :=
  [.step (.set 5 (.reg 3)) 1 1,
   .step (.cmp .eq (.reg 5) (.lit 0)) 17 2,
   .step (.load 6 0 (.reg 5)) 3 18,
   .step (.cmp .eq (.reg 6) (.lit 0)) 4 5,
   .ret true,
   .step (.bin .add 7 (.reg 5) (.lit 10)) 6 6,
   .step (.load 8 0 (.reg 7)) 7 18,
   .step (.bin .sub 9 (.reg 6) (.lit 1)) 8 8,
   .step (.select .eq 9 (.reg 4) (.lit 0) (.lit 0) (.reg 9)) 9 9,
   .step (.call push [] [1,2,5,6,8,4,9] []) 10 18,
   .step (.cmp .eq (.reg 8) (.lit 0)) 11 12,
   .ret true,
   .step (.set 5 (.reg 8)) 13 13,
   .step (.cmp .eq (.reg 4) (.lit 0)) 16 14,
   .step (.bin .add 10 (.reg 7) (.reg 6)) 15 15,
   .step (.load 5 0 (.reg 10)) 16 18,
   .jump 1,.ret true,.ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  helper : Target p
  body : Body q (code helper.name) 6
  push : Body helper.proc Push.code 4

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 9
  return ⟨t,(← body? q (code t.name) 6).down,(← body? t.proc Push.code 4).down⟩

def args (g : Region) (root : Nat) (s : Tape) := #[ref g.v.table,s.path.slot,reg s.used,reg root,word g.r]
def base (g : Region) (root : Nat) (s : Tape) (u : Bank) :=
  ((((u.set 0 (ref g.v.table)).set 1 s.path.slot).set 2 (reg s.used)).set 3 (reg root)).put 4 g.r

def state (g : Region) (root a : Nat) (s : Tape) (u : Bank) := (base g root s u).set 5 (reg a)
def node (g : Region) (root : Nat) (t : Node g.v a l h) (s : Tape) (u : Bank) :=
  (state g root a s u).set 6 (reg t.count)

def child (g : Region) (root : Nat) (t : Node g.v a l h) (s : Tape) (u : Bank) :=
  ((node g root t s u).set 7 (reg (a+10))).set 8 (reg (t.child 0))

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 11

def Expect (g : Region) (root k : Nat) (before : Tape) (m : Memory) (P : Post) :=
  ∀ t, g.Ready t k → g.Changed before t → P true (args g root t) m

def Route (p : Checked) (pol : RunPolicy) (q : CheckedProc) (g : Region) (root a l h z : Nat) (m : Memory) (P : Post) :=
  ∀ s, g.Ready s (g.rest l h) → (l < h → g.space s z) → Expect g root (g.first l h) s m P → ∀ u,
    PC p pol q 1 m (state g root a s u) P

def Transfer (p : Checked) (pol : RunPolicy) (q : CheckedProc) (g : Region) (root : Nat)
    (t : Node g.v a l h) (z : Nat) (m : Memory) (P : Post) :=
  ∀ s, g.Ready s (g.at_ (t.rank (leading g.r t.count))) → t.count ≠ 0 → g.space s (z-1) →
    Expect g root (g.first l h) s m P → ∀ u, PC p pol q 10 m (child g root t s u) P

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {P : Post}
  {root a l h z : Nat} (w : Layout p q) (g : Region) {t : Node g.v a l h}

include w

theorem done (post : P true (args g root s) m) (u : Bank) : PC p pol q 17 m (base g root s u) P :=
  At.finish (w.body.site 17) (args g root s) rfl post

private theorem descend (s : Tape) (ready : g.Ready s (g.rest l h)) (room : g.space s z) (info : Links t z)
    (toChild : Transfer p pol q g root t z m P) (after : Expect g root (g.first l h) s m P) (nz : t.count ≠ 0) (u : Bank) :
    PC p pol q 5 m (node g root t s u) P := by
  let i := leading g.r t.count
  have low := leading_low t g.r nz
  have links := info.positive t
  obtain ⟨_,push⟩ := Push.worker (m:=m) (pol:=pol) (p:=p) w.push s t g.r i ready.fits (Push.room ready room links)
  let out := s.push t g.r i
  obtain ⟨next,changed⟩ := ready.push t info room low
  have allow_ : g.space out (z-1) := by
    change s.used+2 + 2*(z-1) ≤ g.cap
    unfold Region.space at room
    omega
  have reduced : t.count.toUInt64 - 1 = (t.count-1).toUInt64 := (congrArg (fun n : Nat => n.toUInt64 - 1)
    (show t.count=t.count-1+1 by omega)).trans (dec _)
  refine At.bin (w.body.site 5) (add a 10) rfl ?_
  refine g.v.load (w.body.site 6) (t.links (Nat.zero_le _)) (show g.v.cell _ = t.child 0 from rfl) rfl rfl ?_
  refine At.bin (w.body.site 7) reduced rfl ?_
  refine Resident.choose (w.body.site 8) (x:=g.r) (v:=0) (i:=0) (j:=t.count-1) rfl rfl rfl rfl ?_
  refine At.call w.helper (w.body.site 9) (fun u => (u.set 1 out.path.slot).set 2 (reg out.used)) push rfl
    (restore_pair rfl) ?_
  exact At.rebase (toChild out next nz allow_ (fun k h e => after k h (changed.trans e))) rfl

theorem header (info : Links t z) (empty : t.count = 0 → l = h) (toChild : Transfer p pol q g root t z m P) :
    Route p pol q g root a l h z m P := by
  intro s ready room after u
  refine testZero (w.body.site 1) (Nat.lt_trans t.base g.v.words) rfl (fun no => (Nat.ne_of_gt t.addr_ no).elim) (fun _ => ?_)
  refine g.v.load (w.body.site 2) t.base t.header rfl rfl ?_
  refine testZero (w.body.site 3) (Nat.lt_of_le_of_lt t.width (by decide)) rfl ?_ ?_
  · intro zero
    have eq : g.rest l h = g.first l h := by simp [Region.first,Region.rest,first,rest,empty zero]
    exact At.finish (w.body.site 4) (args g root s) rfl (after s (eq ▸ ready) .refl)
  · intro nz
    have := t.inside 0 (Nat.pos_of_ne_zero nz)
    exact descend w g s ready (room (by omega)) info toChild after nz u

end Spine

end Traversal

end ViveProofs.Libraries.BTree
