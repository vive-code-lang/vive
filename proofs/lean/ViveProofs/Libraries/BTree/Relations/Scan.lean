-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Read

namespace ViveProofs.Libraries.BTree.Relations.Scan

open Vive.Core Reference Library IndexedSort

def args (t : Trees) (w : Bool) (out : Option Bool) :=
  #[ref t.a.object,ref t.b.object,word (number w),wordOf out]

def base (t : Trees) (w : Bool) (s : Bank) :=
  (((s.set 0 (ref t.a.object)).set 1 (ref t.b.object)).put 2 (number w)).set 3 none

def widths (t : Trees) := if t.a.n ≤ t.b.n/16 then [firstWidth t] else [firstWidth t,secondWidth t]

def spec (t : Trees) (pol : RunPolicy) (w : Bool) (m : Memory) (requests : List Nat) : Post :=
  fun ok vals mem => ∃ r, ok = r.isSome ∧ vals = args t w r ∧
    decided (t.holds w 0 0) r ∧ Bill pol m requests ok mem

def Result (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory)
    (t : Trees) (w : Bool) (requests : List Nat) :=
  ∃ n r mem, Returns p pol n (Machine.frame q (args t w none)) m r.isSome (args t w r) mem ∧
    decided (t.holds w 0 0) r ∧ Bill pol m requests r.isSome mem

theorem result (ran : Produces p pol (Machine.frame q (args t w none)) m (spec t pol w m requests)) :
    Result p pol q m t w requests := by
  obtain ⟨cost,_,_,mem,run_,r,rfl,rfl,claim⟩ := ran
  exact ⟨cost,r,mem,run_,claim⟩

end ViveProofs.Libraries.BTree.Relations.Scan
