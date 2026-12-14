-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Path.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Path

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {n a l h z : Nat}
  (b : Body q code 4) (v : Arena) (fit : n < UInt64.size)

include b fit

private theorem node (t : Node v a l h) (empty : t.count = 0 → l = h)
    (go : ∀ w, w + z*2 = n → t.count ≠ 0 → ∀ s, PC p pol q m v n 2 (state v (t.child 0) (w+2) s)) :
    Scan p pol q m v n a l h z := by
  intro w width s
  refine v.load (b.site 3) t.base t.header rfl rfl ?_
  refine testZero (b.site 4) (Nat.lt_of_le_of_lt t.width (by decide)) rfl ?_ ?_
  · intro z
    have eq : w = n := by simpa [depthWords,empty z] using width
    exact At.jump (b.site 5) (At.rebase (acquire b v fit eq) rfl)
  · intro nz
    have pos := t.inside 0 (Nat.pos_of_ne_zero nz)
    have exact_ : w+z*2=n := by simpa [depthWords,show l < h by omega] using width
    refine At.bin (b.site 6) (add w 2) rfl ?_
    refine At.bin (b.site 7) (add a 10) rfl ?_
    refine v.load (b.site 8) (t.links (Nat.zero_le _)) (show v.cell _ = t.child 0 from rfl) rfl rfl ?_
    exact At.jump (b.site 9) (At.rebase (go w exact_ nz) rfl)

private theorem scan (tree : Tree v a l h z) : Scan p pol q m v n a l h z := by
  induction tree with
  | leaf t marker empty =>
    apply node b v fit t
    · intro z; simpa [Node.left,Node.right,z] using empty 0 (Nat.zero_le _)
    intro w width _ s
    rw [marker]
    refine At.zero (b.site 2) 0 rfl (fun _ => ?_) (by simp)
    exact At.rebase (acquire b v fit width) rfl
  | branch t live full kids ih =>
    have low := Nat.zero_le t.count
    have curr := kids 0 low
    have bound := curr.filled (Nat.lt_of_lt_of_le (by decide) (full 0 low))
    apply node b v fit t (by omega)
    intro w width _ s
    refine testZero (b.site 2) (show t.child 0 < UInt64.size from v.nodes.sized _) rfl (fun eq => (curr.nonzero eq).elim) (fun _ => ?_)
    exact ih 0 low (w+2) (by simp only [depthWords,if_pos bound]; omega) s

omit fit in
theorem worker (valid : Shape v z) :
    ∃ fuel out after, Returns p pol fuel (Machine.frame q (args v none)) m out.isSome (args v out) after ∧
      Granted pol m (needed v z) out after := by
  have proof : Produces p pol (Machine.frame q (args v none)) m (answer v pol m (needed v z)) := by
    let s := (Bank.empty.set 0 (ref v.table)).set 1 (reg v.root)
    have ok := fits v valid
    have size : v.root < UInt64.size := by
      rcases valid with zero|tree
      · rw [zero.1]; decide
      · cases tree with
        | leaf t _ _ | branch t _ _ _ => exact Nat.lt_trans t.base v.words
    refine Produces.start b (n:=7) (s:=s) ?_ rfl
    refine At.set (b.site 0) v.root.toUInt64 rfl ?_
    refine At.set (b.site 1) 0 rfl ?_
    refine testZero (b.site 2) size rfl ?_ ?_
    · intro zero
      rcases valid with nil_|tree
      · exact At.rebase (acquire b v ok (show 0 = needed v z by simp [needed,depthWords,nil_.2.2.1])) rfl
      · exact (tree.nonzero zero).elim
    · intro yes
      rcases valid with nil_|tree
      · exact (yes nil_.1).elim
      · exact At.rebase (scan b v ok tree 0 (Nat.zero_add _)) rfl
  obtain ⟨fuel,_,_,after,ran,out,rfl,rfl,post⟩ := proof
  exact ⟨fuel,out,after,ran,post⟩

end Path

end Traversal

end ViveProofs.Libraries.BTree
