-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Edge.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Edge

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  {addr lo hi depth i : Nat} (g : Layout p q) (v : Arena) (last : UInt64)

include g
variable (t : Node v addr lo hi)

private theorem advance (pos : lo < hi) (live : ∀ i, i ≤ t.count → t.left i < t.right i)
    (more : ∀ i, i ≤ t.count → Route p pol q m v last (t.child i) (t.left i) (t.right i)) (s : Bank) :
    PC p pol q m v last (endpoint last lo hi) 14 (branch v last t s) := by
  refine At.zero (g.down.site 14) last rfl ?_ ?_
  · intro fwd
    have eq : endpoint last lo hi = endpoint last (t.left 0) (t.right 0) := by
      rw [endpoint,endpoint,if_pos pos,if_pos (live 0 (Nat.zero_le _)),if_pos fwd,if_pos fwd]
      rfl
    rw [eq]
    refine At.set (g.down.site 15) (t.child 0).toUInt64 rfl (At.jump (g.down.site 16) (At.jump (g.down.site 19) ?_))
    exact At.rebase (more _ (Nat.zero_le _)) rfl
  · intro rev
    have last_ := Nat.le_refl t.count
    have eq : endpoint last lo hi = endpoint last (t.left t.count) (t.right t.count) := by
      rw [endpoint,endpoint,if_pos pos,if_pos (live _ last_),if_neg rev,if_neg rev]
      simp [Node.right]
    rw [eq]
    refine At.bin (g.down.site 17) (add (addr+10) t.count) rfl ?_
    refine v.load (g.down.site 18) (t.links last_) (show v.cell _ = t.child t.count from rfl) rfl rfl (At.jump (g.down.site 19) ?_)
    exact At.rebase (more _ last_) rfl

private theorem header (empty : t.count = 0 → lo = hi)
    (yes : t.child 0 = 0 → t.count ≠ 0 → ∀ s, PC p pol q m v last (endpoint last lo hi) 8 (node v last addr t.count s))
    (no : t.child 0 ≠ 0 → ∀ s, PC p pol q m v last (endpoint last lo hi) 14 (branch v last t s)) :
    Route p pol q m v last addr lo hi := by
  intro s
  refine v.load (g.down.site 2) t.base t.header rfl rfl ?_
  refine testZero (g.down.site 3) (Nat.lt_of_le_of_lt t.width (by decide)) rfl ?_ ?_
  · intro z
    rw [show endpoint last lo hi = none by simp [endpoint,empty z]]
    exact At.rebase (missing g v last (g.down.site 21)) rfl
  · intro nz
    refine At.bin (g.down.site 5) (add addr 10) rfl ?_
    refine v.load (g.down.site 6) (t.links (Nat.zero_le _)) (show v.cell _ = t.child 0 from rfl) rfl rfl ?_
    refine testZero (g.down.site 7) (show t.child 0 < UInt64.size from v.nodes.sized _) rfl ?_ ?_
    · intro marker; exact At.rebase (yes marker nz) rfl
    · intro child; exact no child s

private theorem route (tree : Tree v addr lo hi depth) : Route p pol q m v last addr lo hi := by
  induction tree with
  | leaf node marker close =>
    have zero := close 0 (Nat.zero_le _)
    exact header g v last node (fun z => by simpa [Node.left,Node.right,z] using zero)
      (fun _ nz => resident g v last node nz close) (fun bad => (bad marker).elim)
  | branch node pos ready kids ih =>
    have pair := node.inside 0 pos
    exact header g v last node (by omega) (fun no => ((kids 0 (Nat.zero_le _)).nonzero no).elim)
      (fun _ => advance g v last node (by omega) (fun i lt => (kids i lt).filled (Nat.lt_of_lt_of_le (by decide) (ready i lt))) ih)

theorem worker (valid : Valid v) : ∃ fuel, Returns p pol fuel (Machine.frame q (args v last none)) m
    (endpoint last 0 v.n).isSome (args v last (binding v.toStore (endpoint last 0 v.n))) m := by
  apply Produces.returns
  refine Produces.start g.down (n:=13) (s:=slots v last Bank.empty) ?_ rfl
  refine At.borrow (g.down.site 0) v.table rfl ?_
  refine At.write (g.down.site 1) 4 v.root.toUInt64 rfl ?_
  rcases valid with nil_|⟨_,tree⟩
  · rw [show endpoint last 0 v.n = none by simp [endpoint,nil_.2.2]]
    refine v.eof (g.down.site 2) nil_.2.1 rfl (k:=v.root.toUInt64) rfl ?_
    exact At.rebase (missing g v last (g.down.site 20)) rfl
  · exact route g v last tree Bank.empty

end Edge

end ViveProofs.Libraries.BTree
