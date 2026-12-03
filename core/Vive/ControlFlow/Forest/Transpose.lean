-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Forest.Traversal

/-! The indexed transpose inserts each predecessor exactly at its
    target. It has the same number of sites even on partial graphs. -/
namespace Vive.ControlFlow.Forest

def insert (src : Nat) (out : Graph) (dst : Nat) := out.modify dst (src :: ·)
def attach (edges : Graph) (out : Graph) (pc : Nat) := edges[pc]!.foldl (insert pc) out

private theorem loop {xs : List α} {op : α → σ → σ}
    {f : (x : α) → x ∈ xs → σ → Id (ForInStep σ)}
    (h : ∀ x p v, f x p v = .yield (op x v)) :
    forIn' xs initial f = xs.foldl (fun v x => op x v) initial := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn'_cons,h,List.foldl_cons]
    exact ih (fun _ _ _ => h _ _ _)

private theorem updates (src : Nat) (out : Graph) (xs : List Nat) :
    (forIn (m := Id) xs out fun dst acc => (ForInStep.yield (acc.modify dst (src :: ·)) : Id _)) =
      xs.foldl (insert src) out := List.forIn_yield_eq_foldl _ _

theorem transpose_eq (edges : Graph) :
    transpose edges = (List.range edges.size).foldl (attach edges) (Array.replicate edges.size []) := by
  simp only [transpose,Std.Range.forIn'_eq_forIn'_range',Id.run,bind,pure]
  let indices := List.range' 0 ([:edges.size] : Std.Range).size
  have eq : indices = List.range edges.size := by simp [indices,Std.Range.size,List.range_eq_range']
  rw [←eq]
  apply loop (op := fun i s => attach edges s i)
  intro i m s
  have h : i ∈ indices := m
  rw [eq] at h
  have hi := List.mem_range.mp h
  simp only [attach,getElem!_pos edges i hi,updates]

private theorem many_size (targets : List Nat) (out : Graph) :
    (targets.foldl (insert src) out).size = out.size := by
  induction targets generalizing out with
  | nil => rfl
  | cons x xs ih => simp [List.foldl_cons,ih,insert]

@[simp] theorem attach_size : (attach graph out i).size = out.size := many_size _ _

private theorem row_size (indices : List Nat) (out : Graph) :
    (indices.foldl (attach graph) out).size = out.size := by
  induction indices generalizing out <;> simp_all

@[simp] theorem transpose_size (graph : Graph) : (transpose graph).size = graph.size := by
  simp [transpose_eq,row_size]

theorem inserted (inside : i < out.size) :
    k ∈ (insert src out dst)[i]! ↔ k ∈ out[i]! ∨ (k = src ∧ i = dst) := by
  unfold insert
  have hi : i < (out.modify dst (src :: ·)).size := by simpa using inside
  rw [getElem!_pos _ i hi,Array.getElem_modify,getElem!_pos _ i inside]
  by_cases eq : i = dst
  · simp [eq,or_comm]
  · simp [eq,Ne.symm eq]

private theorem many (targets : List Nat) (out : Graph) (inside : i < out.size) :
    k ∈ (targets.foldl (insert src) out)[i]! ↔ k ∈ out[i]! ∨ (k = src ∧ i ∈ targets) := by
  induction targets generalizing out with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih _ (by simpa [insert] using inside),inserted inside]
    simp [and_or_left,or_assoc]

private theorem incoming (indices : List Nat) (out : Graph) (inside : i < out.size) :
    k ∈ (indices.foldl (attach graph) out)[i]! ↔ k ∈ out[i]! ∨ (k ∈ indices ∧ i ∈ graph[k]!) := by
  induction indices generalizing out with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih _ (by simpa using inside),attach,many _ out inside]
    by_cases same : k = x
    · subst k; by_cases h : i ∈ graph[x]! <;> simp [h]
    · simp [same]

theorem reversed (hi : v < graph.size) :
    u ∈ (transpose graph)[v]! ↔ u < graph.size ∧ v ∈ graph[u]! := by
  rw [transpose_eq,incoming _ _ (by simpa using hi)]
  have bound : v < (Array.replicate graph.size ([] : List Nat)).size := by simpa
  rw [getElem!_pos (Array.replicate graph.size ([] : List Nat)) v bound]
  simp

theorem reverse_valid (graph : Graph) : Valid (transpose graph) := by
  intro i inside j m
  rw [transpose_size] at inside ⊢
  exact ((reversed inside).mp m).1

end Vive.ControlFlow.Forest
