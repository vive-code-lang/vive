-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Edge.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Edge

open Resident (dropRef)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  {addr lo hi depth i : Nat} (g : Layout p q) (v : Arena) (last : UInt64)

include g
variable (t : Node v addr lo hi)

private theorem advance (pos : lo < hi) (live : ∀ i, i ≤ t.count → t.left i < t.right i)
    (more : ∀ i, i ≤ t.count → Route p pol q m v last (t.child i) (t.left i) (t.right i)) (s : Bank) :
    PC p pol q m v last (endpoint last lo hi) 6 (branch v last t s) := by
  refine At.zero (g.body.site 6) last rfl ?_ ?_
  · intro fwd
    have eq : endpoint last lo hi = endpoint last (t.left 0) (t.right 0) := by
      rw [endpoint,endpoint,if_pos pos,if_pos (live 0 (Nat.zero_le _)),if_pos fwd,if_pos fwd]
      rfl
    rw [eq]
    refine At.write (g.body.site 7) 7 (t.child 0).toUInt64 rfl (At.jump (g.body.site 8) ?_)
    exact At.rebase (more _ (Nat.zero_le _)) rfl
  · intro rev
    have last_ := Nat.le_refl t.count
    have eq : endpoint last lo hi = endpoint last (t.left t.count) (t.right t.count) := by
      rw [endpoint,endpoint,if_pos pos,if_pos (live _ last_),if_neg rev,if_neg rev]
      simp [Node.right]
    rw [eq]
    refine At.compute (g.body.site 9) 8 (add (addr+10) t.count) rfl ?_
    refine v.load (g.body.site 10) (t.links last_) (show v.cell _ = t.child t.count from rfl) rfl rfl (At.jump (g.body.site 11) ?_)
    exact At.rebase (more _ last_) rfl

private theorem header (empty : t.count = 0 → lo = hi)
    (yes : t.child 0 = 0 → t.count ≠ 0 → ∀ s, PC p pol q m v last (endpoint last lo hi) 12 (node v last addr t.count s))
    (no : t.child 0 ≠ 0 → ∀ s, PC p pol q m v last (endpoint last lo hi) 6 (branch v last t s)) :
    Route p pol q m v last addr lo hi := by
  intro s
  refine v.load (g.body.site 1) t.base t.header rfl rfl ?_
  refine testZero (g.body.site 2) (Nat.lt_of_le_of_lt t.width (by decide)) rfl ?_ ?_
  · intro z
    rw [show endpoint last lo hi = none by simp [endpoint,empty z]]
    exact At.rebase (missing g v last) rfl
  · intro nz
    refine At.compute (g.body.site 3) 8 (add addr 10) rfl ?_
    refine v.load (g.body.site 4) (t.links (Nat.zero_le _)) (show v.cell _ = t.child 0 from rfl) rfl rfl ?_
    refine testZero (g.body.site 5) (show t.child 0 < UInt64.size from v.nodes.sized _) rfl ?_ ?_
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
  obtain ⟨_,nodes⟩ := Nodes.worker (p:=p) (m:=m) (pol:=pol) g.child v
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=10) (s:=slots v last Bank.empty) ?_ rfl
  refine At.call g.nodes (g.body.site 0) (fun s => (s.set 3 (ref v.table)).set 7 (reg v.root)) nodes rfl
    (by exact Nat.le_refl 3) (restore_pair (by simp) (by simp) rfl) ?_
  rcases valid with nil_|⟨_,tree⟩
  · rw [show endpoint last 0 v.n = none by simp [endpoint,nil_.2.2]]
    refine v.eof (g.body.site 1) nil_.2.1 rfl (k:=v.root.toUInt64) rfl ?_
    exact At.rebase (missing g v last) rfl
  · exact route g v last tree Bank.empty

end Edge

end ViveProofs.Libraries.BTree
