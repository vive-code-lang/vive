-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Retain.Model
import ViveProofs.Libraries.IndexedSort.Records
import ViveProofs.Libraries.IndexedSort.Arithmetic
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.BinaryHeap.Retain

open Vive.Core Reference Library IndexedSort
open Resident (Storage)
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

def openCode : List Instr :=
  [.step (.unpack 0 [2]) 1 1,
   .step (.len 3 2) 2 2,
   .step (.set 4 (.lit 0)) 3 3,
   .step (.pack 1 [2, 3, 4]) 4 4,
   .ret true]
def keepCode : List Instr :=
  [.step (.unpack 0 [1, 2, 3]) 1 1,
   .step (.cmp .eq (.reg 2) (.lit 0)) 2 4,
   .step (.pack 0 [1, 2, 3]) 3 3,
   .ret false,
   .step (.bin .sub 2 (.reg 2) (.lit 1)) 5 5,
   .step (.pack 0 [1, 2, 3]) 6 6,
   .ret true]

def owns (s : State) := #[some s.owner]
def pending (s : State) := decide (0<s.todo)

theorem start (g : Body q openCode 3) (cap : Nat) (xs : Storage) (fit : xs.size<UInt64.size) :
    ∃ n, Returns p pol n (Machine.frame q #[some (object cap xs),none]) m true
      #[none,some (State.start cap xs fit).owner] m := by
  apply Produces.returns
  refine Produces.start g (n:=5) (s:=Bank.empty.set 0 (some (object cap xs))) ?_ rfl
  refine Records.unpack (g.site 0) [.buffer cap xs] rfl ?_
  refine At.write (g.site 1) 3 xs.size.toUInt64 rfl ?_
  refine At.write (g.site 2) 4 0 rfl ?_
  refine Records.pack (g.site 3) (State.start cap xs fit).fields rfl ?_
  exact At.finish (g.site 4) #[none,some (State.start cap xs fit).owner] rfl ⟨rfl,rfl,rfl⟩

theorem keep (g : Body q keepCode 3) (s : State) :
    ∃ n, Returns p pol n (Machine.frame q (owns s)) m (pending s) (owns s.keep) m := by
  apply Produces.returns
  refine Produces.start g (n:=4) (s:=Bank.empty.set 0 (some s.owner)) ?_ rfl
  refine Records.unpack (g.site 0) s.fields rfl ?_
  refine Resident.testEq (g.site 1) (j:=0) rfl rfl (Nat.lt_of_le_of_lt s.live s.fit) (by decide) ?_ ?_
  · intro exhausted
    have eq : s.keep=s := by cases s; simp_all [State.keep]
    rw [eq,show pending s=false by simp [pending,exhausted]]
    refine Records.pack (g.site 2) s.fields rfl ?_
    exact At.finish (g.site 3) (owns s) rfl ⟨rfl,rfl,rfl⟩
  intro live
  rw [show pending s=true by simp [pending];omega]
  refine At.bin (g.site 4) (subtract (show 1≤s.todo by omega)) rfl ?_
  refine Records.pack (g.site 5) s.keep.fields rfl ?_
  exact At.finish (g.site 6) (owns s.keep) rfl ⟨rfl,rfl,rfl⟩

end ViveProofs.Libraries.BinaryHeap.Retain
