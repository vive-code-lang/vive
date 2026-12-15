-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Storage
import ViveProofs.Libraries.IndexedSort.Records
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.BinaryHeap.Guard

open Vive.Core Reference Library IndexedSort
open Resident (Storage)

def code : List Instr :=
  [.step (.borrow 3 0 ⟨false,[0]⟩) 1 1,
   .step (.len 2 3) 2 2,
   .step (.drop 3) 3 3,
   .step (.cmp .eq (.reg 2) (.lit 0)) 4 5,
   .ret false,
   .step (.pack 1 [0]) 6 6,
   .ret true]
def closeCode : List Instr :=
  [.step (.unpack 0 [1]) 1 1,
   .ret true]

def image (cap : Nat) (xs : Storage) := Value.record [object cap xs]

def start (cap : Nat) (xs : Storage) := #[some (object cap xs),none]
def opened (cap : Nat) (xs : Storage) := #[none,some (image cap xs)]
def full (xs : Storage) := decide (xs.size≠0)

theorem acquire (g : Body q code 2) (cap : Nat) (xs : Storage) (fit : xs.size<UInt64.size) :
    ∃ n, Returns p pol n (Machine.frame q (start cap xs)) m (full xs)
      (if full xs then opened cap xs else start cap xs) m := by
  apply Produces.returns
  refine Produces.start g (n:=4) (s:=Bank.empty.set 0 (some (object cap xs))) ?_ rfl
  refine At.borrow (g.site 0) (.buffer cap xs) rfl ?_
  refine At.write (g.site 1) 2 xs.size.toUInt64 rfl ?_
  refine Resident.dropRef (g.site 2) (.buffer cap xs) rfl ?_
  refine Resident.testEq (g.site 3) (j:=0) rfl rfl fit (by decide) ?_ ?_
  · intro empty
    rw [show full xs=false by simp [full,empty]]
    exact At.finish (g.site 4) (start cap xs) rfl ⟨rfl,rfl,rfl⟩
  intro on
  rw [show full xs=true by simp [full,on]]
  refine Records.pack (g.site 5) [object cap xs] rfl ?_
  exact At.finish (g.site 6) (opened cap xs) rfl ⟨rfl,rfl,rfl⟩

theorem close (g : Body q closeCode 0) (cap : Nat) (xs : Storage) :
    ∃ n, Returns p pol n (Machine.frame q #[some (image cap xs),none]) m true #[none,some (object cap xs)] m := by
  apply Produces.returns
  refine Produces.start g (n:=2) (s:=Bank.empty.set 0 (some (image cap xs))) ?_ rfl
  refine Records.unpack (g.site 0) [object cap xs] rfl ?_
  exact At.finish (g.site 1) #[none,some (object cap xs)] rfl ⟨rfl,rfl,rfl⟩

end ViveProofs.Libraries.BinaryHeap.Guard
