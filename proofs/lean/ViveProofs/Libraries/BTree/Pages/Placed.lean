-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Model.Tree
import ViveProofs.Libraries.BTree.Pages.Binds
import ViveProofs.Libraries.BTree.Pages.EraseLeaf
import ViveProofs.Libraries.BTree.Pages.Shrink.Model

namespace ViveProofs.Libraries.BTree.Pages

variable {v : Arena} {r : Row}

theorem Family.flatRank (x : Family w 0 r) (live : i ≤ r.count) : r.start i=i ∧ r.stop i=i := by
  have empty (j : Nat) (low : j ≤ r.count) : r.stop j=r.start j := by
    rw [Row.stop,(x _ low).isGap];rfl
  induction i with
  | zero => simp [empty 0 live]
  | succ j ih =>
    rw [empty (j+1) live,r.next (by omega),(ih (by omega)).2]
    exact ⟨rfl,rfl⟩

/-- Interpret a mutable page in the shared ordered reader model. -/
def node (b : Block v.nodes a h r) (s : Binds v.toStore lo r.slots) : Node v a lo (lo+r.slots.length) where
  range := by omega
  last := s.bound
  addr_ := b.hdr.positive
  size := b.hdr.size
  count := r.count
  width := b.hdr.bound
  header := b.hdr.count
  rank := fun i => lo+r.stop i
  inside := by
    intro i low
    have := r.next low
    have := r.end_ (i:=i+1) (by omega)
    unfold Row.stop at *
    omega
  ordered := by
    intro i j ij low
    have := r.ordered ij (by omega)
    unfold Row.stop at *
    omega
  binding := fun i low => (b.read.key i low).trans (s.key low)

theorem bounds (b : Block v.nodes a h r) (s : Binds v.toStore lo r.slots) (low : i ≤ r.count) :
    (node b s).left i = lo+r.start i ∧ (node b s).right i = lo+r.stop i := by
  change (if i=0 then lo else lo+r.stop (i-1)+1)=_ ∧ (if i<r.count then _ else _)=_
  constructor
  · cases i with
    | zero => simp
    | succ i => simp [r.next (i:=i) (by omega),Nat.add_assoc]
  by_cases next : i<r.count
  · simp [next,node]
  have : i=r.count := by omega
  simp [this]

private theorem balanced (v : Arena) (h : Nat) :
    ∀ (t : Part) (lo : Nat), Live v.nodes (h+1) t → (h≠0 → 0 < v.cell t.addr) → Binds v.toStore lo t.slots →
      Tree v t.addr lo (lo+t.slots.length) (h+1) := by
  induction h with
  | zero =>
    intro t lo tree _ order
    obtain ⟨r,eq,b⟩ := tree.unpack
    have list_ : t.slots=r.slots := congrArg Part.slots eq
    rw [list_] at order ⊢
    refine .leaf (node b order) (b.hdr.marker rfl) ?_
    intro i low
    obtain ⟨left,right⟩ := bounds b order low
    rw [left,right,Row.stop,(b.kids i low).isGap]
    rfl
  | succ h ih =>
    intro t lo tree nonzero order
    obtain ⟨r,eq,b⟩ := tree.unpack
    have list_ : t.slots=r.slots := congrArg Part.slots eq
    rw [list_] at order ⊢
    let n := node b order
    have live : 0 < n.count := n.header ▸ nonzero (by omega)
    have edge (i : Nat) (low : i ≤ n.count) : n.child i=(r.child i).addr := b.read.child i low (by omega)
    refine .branch n live ?_ ?_
    · intro i low
      rw [edge i low]
      exact (b.kids i low).2 (by omega)
    intro i low
    obtain ⟨left,right⟩ := bounds b order low
    have child := b.kids i low
    have positive : 0 < v.cell (r.child i).addr := Nat.lt_of_lt_of_le (by decide) (child.2 (by omega))
    rw [edge i low,left,right,Row.stop,←Nat.add_assoc]
    exact ih _ _ child.1 (fun _ => positive) (order.child low)

structure Placed (v : Arena) (t : Part) (h : Nat) : Prop where
  root : Root v.nodes t h
  addr : t.addr=v.root
  length : t.slots.length=v.n
  keys : Binds v.toStore 0 t.slots

theorem Placed.valid (s : Placed v t h) : Valid v := by
  have tree := balanced v h _ 0 s.root.live s.root.branch s.keys
  rw [s.addr,s.length,Nat.zero_add] at tree
  exact .inr ⟨_,tree⟩

end ViveProofs.Libraries.BTree.Pages
