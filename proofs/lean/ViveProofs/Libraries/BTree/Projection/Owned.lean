-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Memory
import ViveProofs.Libraries.IndexedSort.Delegate
import ViveProofs.Libraries.IndexedSort.Records

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Owned

abbrev wrap (x : Value) := Value.record [x]

def args (x : Value) : Option Value → Slots
  | none => #[some x,none]
  | some y => #[none,some y]

def code (worker : String) : List Instr :=
  [.step (.unpack 0 [2]) 1 1,
   .step (.call worker [] [2,3] []) 2 4,
   .step (.pack 1 [3]) 3 3,.ret true,
   .step (.pack 0 [2]) 5 5,.ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 2
def inspect (p : Checked) (q : CheckedProc) {Contract : CheckedProc → Type} (read_ : ∀ t, Option (Contract t)) :=
  delegate p q 1 code 2 read_

/-- The outer record changes hands exactly when the inner one does. -/
theorem lift (target_ : Target p) (body : Body q (code target_.name) 2) (x : Value) (y : Option Value)
    (ran : Returns p pol cost (Machine.frame target_.proc (args x none)) m y.isSome (args x y) mem) :
    ∃ n, Returns p pol n (Machine.frame q (args (wrap x) none)) m y.isSome (args (wrap x) (y.map wrap)) mem := by
  apply Produces.returns
  refine Produces.start body (n:=4) (s:=Bank.empty.set 0 (some (wrap x))) ?_ rfl
  refine Records.unpack (body.site 0) [x] rfl ?_
  cases y with
  | none =>
    refine At.call target_ (body.site 1) id ran rfl (restore_keep rfl) ?_
    refine Records.pack (body.site 4) [x] rfl ?_
    exact At.finish (body.site 5) (args (wrap x) none) rfl ⟨rfl,rfl,rfl⟩
  | some out =>
    refine At.call target_ (body.site 1) (fun u => (u.set 2 none).set 3 (some out)) ran rfl (restore_pair rfl) ?_
    refine Records.pack (body.site 2) [out] rfl ?_
    exact At.finish (body.site 3) (args (wrap x) (wrap out)) rfl ⟨rfl,rfl,rfl⟩

end Owned

end ViveProofs.Libraries.BTree
