-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Path.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Path

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {n a l h z : Nat}
  (b : Body q code 4) (v : Arena) (fit : n < UInt64.size)

include b in
private theorem down (t : Node v a l h) (s : Bank)
    (go : ∀ s, PC p pol q m v n 5 (state v (t.child 0) (w+2) s)) :
    PC p pol q m v n 5 (state v a w s) := by
  refine testZero (b.site 5) (Nat.lt_trans t.base v.words) rfl (fun zero => ?_) (fun _ => ?_)
  · have := t.addr_; omega
  refine At.bin (b.site 6) (add w 2) rfl ?_
  refine At.bin (b.site 7) (add a 10) rfl ?_
  refine v.load (b.site 8) (t.links (Nat.zero_le _)) (show v.cell _ = t.child 0 from rfl) rfl rfl ?_
  exact At.jump (b.site 9) (At.rebase go rfl)

include b fit in
private theorem scan (tree : Tree v a l h z) (w : Nat) (width : w + z*2 = n) (s : Bank) :
    PC p pol q m v n 5 (state v a w s) := by
  induction tree generalizing w s with
  | leaf t marker _ =>
    refine down b v t s (fun u => ?_)
    rw [marker]
    refine At.zero (b.site 5) 0 rfl (fun _ => ?_) (by simp)
    exact At.rebase (acquire b v fit width) rfl
  | branch t _ _ _ ih =>
    exact down b v t s (ih 0 (Nat.zero_le _) (w+2) (by omega))

private theorem empty (tree : Tree v a l h z) (zero : v.cell a = 0) : l = h := by
  cases tree with
  | leaf t _ closed =>
    rw [t.header] at zero
    simpa [Node.left,Node.right,zero] using closed 0 (Nat.zero_le _)
  | branch t live _ _ => rw [t.header] at zero; omega

include b in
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
    refine At.set (b.site 0) 0 rfl ?_
    refine testZero (b.site 1) size rfl ?_ ?_
    · intro zero
      rcases valid with nil_|tree
      · exact At.rebase (acquire b v ok (show 0 = needed v z by simp [needed,depthWords,nil_.2.2.1])) rfl
      · exact (tree.nonzero zero).elim
    · intro yes
      rcases valid with nil_|tree
      · exact (yes nil_.1).elim
      · have addr : v.root < v.nodes.size := by
          cases tree with | leaf t _ _ | branch t _ _ _ => exact t.base
        refine v.load (b.site 2) addr (Eq.refl (v.cell v.root)) rfl rfl ?_
        refine testZero (b.site 3) (show v.cell v.root < UInt64.size from v.nodes.sized _) rfl ?_ ?_
        · intro zero
          exact At.rebase (acquire b v ok (show 0 = needed v z by simp [needed,depthWords,←empty v tree zero])) rfl
        · intro nz
          refine At.set (b.site 4) v.root.toUInt64 rfl ?_
          have pos := tree.filled (Nat.pos_of_ne_zero nz)
          exact At.rebase (scan b v ok tree 0 (by simp [needed,depthWords,pos])) rfl
  obtain ⟨fuel,_,_,after,ran,out,rfl,rfl,post⟩ := proof
  exact ⟨fuel,out,after,ran,post⟩

end Path

end Traversal

end ViveProofs.Libraries.BTree
