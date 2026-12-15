-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ContentKey
import Vive.Core.Reference.Library.Adapter.Proof

namespace Vive.Core.Reference.Library.ContentKey
open Machine Adapter
def args [ContentKey K] (key : K) (state : UInt64) := #[some (view key),word state]
def pair [ContentKey K] (a b : K) (answer : UInt64) := #[some (view a),some (view b),word answer]

structure Hashing (K : Type) [ContentKey K] (folding : Bool) (p : Checked) (q : CheckedProc) where
  cost : Cost
  run : ∀ {pol mem} (k : K) s, Returns p pol (cost.bound (units k))
    (frame q (args k s)) mem true (args k (if folding then fold k s else digest k)) mem

structure Comparing (K : Type) [ContentKey K] (p : Checked) (q : CheckedProc) where
  cost : Cost
  run : ∀ {pol mem} (a b : K), Returns p pol (cost.bound (units b))
    (frame q (pair a b 1)) mem true (pair a b (if same a b then 1 else 0)) mem

class Operations (K : Type) [ContentKey K] where
  digest? [DecidableEq Instr] (folding : Bool) (p : Checked) (q : CheckedProc) : Option (Hashing K folding p q)
  equal? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Comparing K p q)

instance : Operations OwnerKey.Key where
  digest? folding _ q := match folding with
  | false => none
  | true => do
    let c ← OwnerKey.Fold.certify? q
    return ⟨⟨6,5⟩,fun x s => by
      change Returns _ _ (6+5*x.cells.size) _ _ _ _ _
      rw [Nat.add_comm 6]
      exact OwnerKey.Fold.Certificate.folds c.down x s⟩
  equal? _ q := do
    let c ← OwnerKey.Equal.certify? q
    return ⟨⟨7,6⟩,fun x y => by
      change Returns _ _ (7+6*y.cells.size) _ _ _ _ _
      rw [Nat.add_comm 7]
      exact OwnerKey.Equal.Certificate.compares c.down x y 1⟩

end Vive.Core.Reference.Library.ContentKey
