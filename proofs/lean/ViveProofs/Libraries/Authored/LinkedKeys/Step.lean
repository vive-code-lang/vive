-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.LinkedKeys.Frame

/-! A successful borrow yields the actual node value. The
    generated comparator’s middle rank is equivalent to
    equality of the declared structural keys. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Membership
open Reference Reference.Library Collection.Linked IndexedSort
def compared (a : Arena) (x : Value) (n : Node) (prior rank : UInt64) (s : Bank) :=
  (state a x n.id prior s).put 3 rank
variable (z : Kernel rs ty p q) {a : Arena} {n : Node}
theorem rank (live : Collection.Linked.Resident a n) (u : z.cmp.key.Ready n.item) (v : z.cmp.key.Ready x)
    (next : ∀ r,StructuralKeys.Answer .order z.cmp.key n.item x r → ∀ s,At p pol q 16 11 m (compared a x n prior r s) P) (s : Bank) :
    At p pol q 16 6 m (state a x n.id prior s) P := by
  let w := n.id-1
  let b := z.cmp.body
  let candidate := ((state a x n.id prior s).put 15 w)
  refine At.write (b.site 6) 15 w rfl ?_
  refine At.advance (ok:=true) (after:=m) (t:=candidate.set 5 (IndexedSort.ref n.item)) (b.site 7) ?_ ?_
  · change runOp _ (packed 16 candidate) _ (.borrowCell 5 6 (.reg 15))=_
    rw [loan live (slots:=packed 16 candidate) rfl rfl,Keys.packed_set]
  refine At.write (b.site 8) 3 1 rfl ?_
  refine z.cmp.invoke (b.site 9) u v rfl (fun _ => rfl) ?_
  intro r h
  refine Resident.dropRef (b.site 10) n.item rfl ?_
  exact At.rebase (next r h) rfl

include z in
theorem continue_ (h : a.At l n k)
    (next : ∀ s,At p pol q 16 5 m (state a x k k s) P) (s : Bank) :
    At p pol q 16 12 m (compared a x n prior rank_ s) P := by
  let slots := compared a x n prior rank_ s
  let run := Neighbor.run (m:=m) (pol:=pol) z.reads a h prior
  let b := z.cmp.body
  have res : ([7,12,13,14].map (fun i => (packed 16 (slots.put 14 k))[i]!)).toArray=Neighbor.args a n.id k := rfl
  refine At.call z.link (b.site 12) (·.put 14 k) run rfl (by exact Nat.le_refl 4) (restore_set (by simp) res) ?_
  refine At.write (b.site 13) 12 k rfl (At.jump (b.site 14) ?_)
  exact At.rebase next rfl
end Membership

end ViveProofs.Libraries.Authored
