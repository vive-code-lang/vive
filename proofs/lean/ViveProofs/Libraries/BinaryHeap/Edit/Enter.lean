-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Edit.Model
import ViveProofs.Libraries.BinaryHeap.Guard.Loan

namespace ViveProofs.Libraries.BinaryHeap.Edit

open Vive.Core Reference Library IndexedSort

def enterCode : List Instr :=
  [.step (.unpack 0 [4]) 1 1,
   .step (.unpack 4 [5]) 2 2,
   .step (.compactOpen 3 5 (.lit 0)) 3 3,
   .step (.compactNext 3 2) 8 4,
   .step (.compactClose 5 3) 5 4,
   .step (.pack 4 [5]) 6 6,
   .step (.pack 0 [4]) 7 7,
   .ret false,
   .step (.pack 1 [3]) 9 9,
   .ret true]

def args (cap : Nat) (xs : List Value) := #[some (Guard.image cap xs.toArray),none,none]
def checkout (cap : Nat) (xs : List Value) := match xs with
  | [] => args cap xs
  | v::rest => #[none,some (owner cap rest),some v]

theorem enter (g : Body q enterCode 3) (cap : Nat) (xs : List Value) :
    ∃ n, Returns p pol n (Machine.frame q (args cap xs)) m (!xs.isEmpty) (checkout cap xs) m := by
  apply Produces.returns
  refine Produces.start g (n:=6) (s:=Bank.empty.set 0 (some (Guard.image cap xs.toArray))) ?_ rfl
  refine Records.unpack (g.site 0) [object cap xs.toArray] rfl ?_
  refine Records.unpack (g.site 1) [.buffer cap xs.toArray] rfl ?_
  let src := Bank.empty.set 5 (some (.buffer cap xs.toArray))
  let open_ := Bank.empty.set 3 (some (.compact cap ⟨#[],0,xs⟩))
  refine At.advance (g.site 2) (ok:=true) (after:=m) (t:=open_) ?_ ?_
  · change runOp pol (packed 6 src) m (.compactOpen 3 5 (.lit 0))=_
    rw [compactOpen_at pol (packed 6 src) m 5 3 cap xs.toArray (.lit 0) 0 rfl rfl]
    simp only [UInt64.toNat_zero,Nat.zero_le,↓reduceIte,Vive.Core.Compaction.startAt,List.take_zero,
      List.drop_zero,List.toList_toArray]
    rfl
  cases xs with
  | nil =>
    refine At.test (g.site 3) false rfl ?_
    refine At.advance (g.site 4) (ok:=true) (t:=src) (after:=m) rfl ?_
    refine Records.pack (g.site 5) [.buffer cap #[]] rfl ?_
    refine Records.pack (g.site 6) [object cap #[]] rfl ?_
    exact At.finish (g.site 7) (checkout cap []) rfl ⟨rfl,rfl,rfl⟩
  | cons x ys =>
    let held := Value.compact cap (exposed ys)
    refine At.advance (g.site 3) (ok:=true) (t:=(Bank.empty.set 3 (some held)).set 2 (some x)) (after:=m) rfl ?_
    refine Records.pack (g.site 8) [held] rfl ?_
    exact At.finish (g.site 9) (checkout cap (x::ys)) rfl ⟨rfl,rfl,rfl⟩

end ViveProofs.Libraries.BinaryHeap.Edit
