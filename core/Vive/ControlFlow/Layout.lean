-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Forest.Traversal

namespace Vive.ControlFlow

/-- The positions of the reachable blocks in reverse postorder. -/
structure Layout (edges : Forest.Graph) where
  order : Array Nat
  private rank : Array Nat
  rooted : Forest.Rooted edges 0 order.toList
  private inverse : ∀ i < order.size, rank[order[i]!]?.getD 0 = i

def Layout.position (l : Layout edges) (pc : Nat) := l.rank[pc]?.getD 0

theorem Layout.entry (l : Layout edges) : l.order[0]? = some 0 := by simpa using l.rooted.first

theorem Layout.source (l : Layout edges) (i : Nat) (inside : i < l.order.size) :
    l.position l.order[i]! = i := l.inverse i inside

theorem Layout.locate (l : Layout edges) (emitted : pc ∈ l.order.toList) :
    l.order[l.position pc]? = some pc := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem emitted
  have bound : i < l.order.size := by simpa using hi
  simpa [getElem!_pos,bound] using congrArg (fun n => l.order[n]?) (l.source i bound)

theorem Layout.target (l : Layout edges) (emitted : pc ∈ l.order.toList)
    (atPC : edges[pc]? = some next) (taken : dst ∈ next) :
    l.order[l.position dst]? = some dst := by
  obtain ⟨h,eq⟩ := Array.getElem?_eq_some_iff.mp atPC
  exact l.locate (l.rooted.closed pc emitted dst (by simpa [getElem!_pos,h,eq] using taken))

private def positions (tree : List Nat) (i : Nat) (rank : Array Nat)
    (inside : ∀ pc ∈ tree, pc < rank.size) : Array Nat :=
  match tree with
  | [] => rank
  | pc::rest => positions rest (i+1) (rank.set pc i (inside pc List.mem_cons_self))
      (fun v h => by simpa using inside v (List.mem_cons_of_mem _ h))

private theorem positions_other {v : Nat} (absent : v ∉ xs) :
    (positions xs i rank inside)[v]? = rank[v]? := by
  induction xs generalizing i rank with
  | nil => rfl
  | cons pc rest ih =>
    simp only [List.mem_cons,not_or] at absent
    rw [positions,ih absent.2,Array.getElem?_set_ne _ (Ne.symm absent.1)]

private theorem positions_at (distinct : xs.Nodup) (entry : xs[j]? = some v) :
    (positions xs i rank inside)[v]? = some (i+j) := by
  induction xs generalizing i j rank with
  | nil => simp at entry
  | cons pc rest ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp distinct
    rw [positions]
    cases j with
    | zero =>
      cases Option.some.inj entry
      rw [positions_other fresh,Array.getElem?_set_self,Nat.add_zero]
    | succ j =>
      rw [ih unique entry]
      simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

/-- Build the inverse as the tree is numbered. The DFS proof accounts
    for every reachable edge and for each vertex occurring once. -/
def reversePostorder? (edges : Forest.Graph) : Option (Layout edges) :=
  match run : Forest.order? edges 0 with
  | none => none
  | some tree =>
    have shape := Forest.order_spec run
    let order := tree.toArray
    let rank := positions tree 0 (Array.replicate edges.size 0) (by simpa using shape.inside)
    some ⟨order,rank,by simpa [order] using shape,by
      intro i valid
      have h : i < tree.length := by simpa [order] using valid
      have entry : tree[i]? = some order[i]! := by simp [order,h]
      simp [rank,positions_at shape.unique entry]⟩

end Vive.ControlFlow
