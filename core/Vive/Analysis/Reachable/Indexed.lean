-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Unseen

namespace Vive.Analysis.Reachable

/-- A finite index of outgoing edges. A path can end outside the index. -/
class Adjacency (γ : Type) (α : outParam Type) where
  next : γ → α → List α
  keys : γ → List α
  missing : ∀ g k, k ∉ keys g → next g k = []

variable {α γ : Type} [BEq α] [Hashable α]

instance [LawfulBEq α] : Adjacency (Std.HashMap α (List α)) α where
  next g k := g.getD k []
  keys := Std.HashMap.keys
  missing _ _ h := Std.HashMap.getD_eq_fallback (fun m => h (Std.HashMap.mem_keys.mpr m))

variable [Adjacency γ α]

/-- Erased rank for traversals that expand only fresh keys. An unknown
    key has no outgoing edges, so popping it shortens the worklist. -/
abbrev rank (deps : γ) (seen : Std.HashSet α) (todo : List α) :=
  ((unseen (Adjacency.keys deps) seen).length,todo.length)

theorem expand_lt [LawfulBEq α] (deps : γ) (seen : Std.HashSet α)
    (todo : List α) (fresh : ¬seen.contains p) : Prod.Lex Nat.lt Nat.lt
      (rank deps (seen.insert p) (Adjacency.next deps p ++ todo)) (rank deps seen (p::todo)) := by
  unfold rank
  by_cases key : p ∈ Adjacency.keys deps
  · exact Prod.Lex.left _ _ (unseen_insert_lt key fresh)
  · rw [Adjacency.missing deps p key,List.nil_append]
    have eq : unseen (Adjacency.keys deps) (seen.insert p) = unseen (Adjacency.keys deps) seen := by
      apply List.filter_congr
      intro k mem
      have ne : p ≠ k := fun e => key (e.symm ▸ mem)
      simp [Std.HashSet.contains_insert,ne]
    rw [eq]
    exact Prod.Lex.right _ (Nat.lt_succ_self _)

/-- Push neighbors directly onto the worklist. Only membership matters,
    and each key expands at most once, even on a cycle. -/
@[specialize] def visit [LawfulBEq α] (deps : γ) (seen : Std.HashSet α) : List α → Std.HashSet α
  | [] => seen
  | p::todo =>
    if seen.contains p then visit deps seen todo
    else visit deps (seen.insert p) ((Adjacency.next deps p).reverseAux todo)
termination_by work => rank deps seen work
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · simpa only [rank,List.reverseAux_eq,List.length_append,List.length_reverse] using
      expand_lt (p := p) deps seen todo (by assumption)

end Vive.Analysis.Reachable
