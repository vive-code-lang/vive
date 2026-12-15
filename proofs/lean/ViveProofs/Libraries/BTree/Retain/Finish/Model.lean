-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Chain
import ViveProofs.Libraries.BTree.Repack.Worker

namespace ViveProofs.Libraries.BTree.Retain.Finish

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

def source (v : Arena) (f : Choice) (space : v.cells.size ≤ v.links.size) : Repack.Source :=
  { data := survivors v f
    links := (scan v f v.n).links
    dense := false
    read := by
      intro i low
      have live := ((Selection.exact_ f v.n).live i low).1
      exact ⟨(Prefix.scanned v f (Nat.le_refl _)).room space live,
        (Chain.scanned v f space (Nat.le_refl _)).link i low⟩ }

theorem head (v : Arena) (f : Choice) (space : v.cells.size ≤ v.links.size) :
    (Repack.previous (survivors v f) (survivors v f).n).toUInt64 = (scan v f v.n).head := by
  change (previous v f v.n (kept f v.n)).toUInt64 = _
  rw [←(Chain.scanned v f space (Nat.le_refl _)).head]
  exact UInt64.ofNat_toNat

def unchanged (v : Arena) (f : Choice) (k : Nat) : Arena :=
  let u := scan v f k
  {v with toStore := survivors v (complete v f k), links := u.links, free := u.free}

theorem unchanged_map (v : Arena) (f : Choice) (low : k ≤ v.n) :
    (unchanged v f k).object = (scan v f k).map v := by
  have same := complete_same v f low (Nat.le_refl _)
  have count := (survivors_count v (complete v f k)).trans same.1
  have cells : (survivors v (complete v f k)).cells = (scan v f k).cells := same.2.1
  simp only [unchanged,Arena.object,Store.entries,Sparse.map,Sparse.fields,count,cells]
  rfl

def rebuilt (v : Arena) (f : Choice) (w : Indices) (top : Nat) (size : w.size = v.nodes.size) : Arena :=
  let u := scan v f v.n
  {v with
    toStore := survivors v f
    nodes := w
    root := 20
    topNode := top.toUInt64
    freeNode := 0
    links := u.links
    free := u.free
    words := size.symm ▸ v.words}

/-- An early finish implicitly keeps the suffix. Without a removal
    the index and the unvisited links stay exactly as they were. -/
inductive Outcome (v : Arena) (f : Choice) (k : Nat) : Arena → Prop where
  | kept (kept : (scan v f k).removed = 0) : Outcome v f k (unchanged v f k)
  | built (removed : (scan v f k).removed ≠ 0)
      (result : Repack.Built (survivors v (complete v f k)) v.nodes 20 40 0
        (survivors v (complete v f k)).n h out stop) :
      Outcome v f k (rebuilt v (complete v f k) out stop result.size)

theorem Outcome.data (ok : Outcome v f k out) : out.toStore = survivors v (complete v f k) := by
  cases ok <;> rfl

private def node (size : (unchanged v f k).n = v.n)
    (same : ∀ j, j < v.n → (unchanged v f k).slot j = v.slot j)
    (x : Node v a lo hi) : Node (unchanged v f k) a lo hi :=
  ⟨x.range,by rw [size];exact x.last,x.addr_,x.size,x.count,x.width,x.header,x.rank,x.inside,x.ordered,by
    intro i live
    rw [same _ (Nat.lt_of_lt_of_le (x.inside i live).2 x.last)]
    exact x.binding i live⟩

private theorem indexed (size : (unchanged v f k).n = v.n)
    (same : ∀ j, j < v.n → (unchanged v f k).slot j = v.slot j)
    (tree : Tree v a lo hi h) : Tree (unchanged v f k) a lo hi h := by
  induction tree with
  | leaf x marker empty => exact .leaf (node size same x) marker empty
  | branch x pos kids _ ih => exact .branch (node size same x) pos kids ih

theorem Outcome.valid (ok : Outcome v f k out) (valid : Valid v) (low : k ≤ v.n) : Valid out := by
  cases ok with
  | kept no =>
    have unchanged_ := (complete_same v f low (Nat.le_refl _)).2.2.2.trans no
    obtain ⟨count,rank_⟩ := preserved v (complete v f k) v.n unchanged_
    have count_ : (unchanged v f k).n = v.n := count
    have same : ∀ j, j < v.n → (unchanged v f k).slot j = v.slot j := by
      intro j lt
      exact congrArg v.slot (rank_ j lt)
    rcases valid with ⟨a,b,c⟩|⟨h,tree⟩
    · exact .inl ⟨a,b,count_.trans c⟩
    refine .inr ⟨h,?_⟩
    rw [count_]
    exact indexed count_ same tree
  | @built depth tbl top _ h =>
    refine .inr ⟨depth+1,?_⟩
    have tree := h.tree (rebuilt v (complete v f k) tbl top h.size) ⟨rfl,rfl,fun _ _ => rfl⟩
    rw [Nat.zero_add] at tree
    exact tree

end ViveProofs.Libraries.BTree.Retain.Finish
