-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Radix.Read
import ViveProofs.Libraries.Resident.Stable.Model.NaturalRun

namespace ViveProofs.Libraries.Resident.Cached.WordPlanner

open Vive.Core Reference Library IndexedSort

namespace Runs

open KeySort (Rows)
open Stable.NaturalRun (before Chain Span)
open Radix (words IsWord)

def code (keyAt : String) : List Instr :=
  [.step (.set 7 (.reg 1)) 1 1,
   .step (.set 8 (.reg 2)) 2 2,
   .step (.bin .add 3 (.reg 1) (.lit 1)) 3 3,
   .step (.set 4 (.lit 0)) 4 4,
   .step (.cmp .lt (.reg 3) (.reg 2)) 5 17,
   .step (.call keyAt [] [0, 7, 5] []) 6 18,
   .step (.call keyAt [] [0, 3, 6] []) 7 18,
   .step (.cmp .lt (.reg 6) (.reg 5)) 8 9,
   .step (.set 4 (.lit 1)) 9 9,
   .step (.set 5 (.reg 6)) 10 10,
   .step (.drop 6) 11 11,
   .step (.bin .add 3 (.reg 3) (.lit 1)) 12 12,
   .step (.cmp .lt (.reg 3) (.reg 2)) 13 17,
   .step (.call keyAt [] [0, 3, 6] []) 14 18,
   .step (.cmp .eq (.reg 4) (.lit 0)) 15 16,
   .step (.cmp .le (.reg 5) (.reg 6)) 9 17,
   .step (.cmp .le (.reg 5) (.reg 6)) 17 9,
   .ret true,
   .step (.drop 3) 19 19,
   .step (.drop 4) 20 20,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  keyAt : Radix.Read.Source p
  body : Body q (code keyAt.callee.name) 4

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let k ← Radix.Read.inspect p q 5
  return ⟨k,(← body? q (code k.callee.name) 4).down⟩

def flag (back : Bool) := if back then 1 else 0
def args (v : Rows) (first : Nat) (cut back : Option Value) : Slots := #[v.slot,reg first,reg v.n,cut,back]
def answer (v : Rows) (m : Memory) (first : Nat) : Post := fun ok slots after =>
  ∃ cut back, ok = true ∧ slots = args v first (reg cut) (reg (flag back)) ∧ after = m ∧
    Span v.order v.values first v.n cut back

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (v : Rows) (m : Memory) (first pc : Nat) (s : Bank) :=
  At p pol q 9 pc m s (answer v m first)

def base (v : Rows) (first cut : Nat) (back : Bool) (s : Bank) :=
  ((((s.set 0 v.slot).set 1 (reg first)).set 2 (reg v.n)).set 3 (reg cut)).set 4 (reg (flag back))

def step (v : Rows) (first cut : Nat) (back : Bool) (s : Bank) := (base v first cut back s).put 6 (words v cut)
def test (v : Rows) (first cut : Nat) (back : Bool) (s : Bank) := (step v first cut back s).put 5 (words v (cut-1))

abbrev Next (v : Rows) (k : Nat) (back : Bool) := before v.order back (v.values (k-1)) (v.values k)

theorem compare {v : Rows} (key : IsWord v) (pc : q.code[j]? = some (.step (.cmp .le x y) a b))
    (left : readArg (packed n s) x = .ok (words v i)) (right : readArg (packed n s) y = .ok (words v k))
    (yes : v.order.le (v.values i) (v.values k) → At p pol q n a m s P)
    (no : v.order.le (v.values k) (v.values i) → ¬v.order.le (v.values i) (v.values k) → At p pol q n b m s P) :
    At p pol q n j m s P :=
  testLE pc (words v i).toNat_lt (words v k).toNat_lt (by simpa using left) (by simpa using right)
    (fun h => yes (key.le.mpr h)) (fun h => no (key.le.mpr (Nat.le_of_lt h)) (fun o => Nat.not_le.mpr h (key.le.mp o)))

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Rows} {first k : Nat} {back : Bool}
  (g : Layout p q) (key : IsWord v)

theorem branch (g : Layout p q) (key : IsWord v) (s : Bank)
    (good : Next v k back → PC p pol q v m first 9 (test v first k back s))
    (bad : ¬Next v k back → PC p pol q v m first 17 (test v first k back s)) :
    PC p pol q v m first 14 (test v first k back s) := by
  cases back with
  | false =>
    refine At.zero (g.body.site 14) 0 rfl (fun _ => ?_) (by simp)
    exact compare key (i:=k-1) (k:=k) (g.body.site 15) rfl rfl good (fun _ h => bad h)
  | true =>
    refine At.zero (g.body.site 14) 1 rfl (by simp) (fun _ => ?_)
    exact compare key (i:=k-1) (k:=k) (g.body.site 16) rfl rfl (fun h => bad (fun o => o.2 h))
      (fun le ne => good ⟨le,ne⟩)

theorem done (g : Layout p q) (cut : Span v.order v.values first v.n k back) (s : Bank) :
    PC p pol q v m first 17 (base v first k back s) :=
  At.finish (g.body.site 17) (args v first (reg k) (reg (flag back))) rfl ⟨k,back,rfl,rfl,rfl,cut⟩

end Runs

end ViveProofs.Libraries.Resident.Cached.WordPlanner
