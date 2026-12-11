-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas

namespace Vive.Source
namespace Reachable

abbrev Imports := Std.HashMap String (List String)
abbrev Paths := Std.HashSet String

private def unseen (keys : List String) (seen : Paths) := keys.countP (!seen.contains ·)

private theorem remaining (keys : List String) (seen : Paths) (p : String) (fresh : seen.contains p ≠ true) :
    unseen keys (seen.insert p) + keys.count p = unseen keys seen := by
  unfold unseen
  induction keys with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons,List.count_cons,Std.HashSet.contains_insert] at *
    by_cases eq : x = p
    · subst x
      simp [fresh] at *
      omega
    · simp [eq,Ne.symm eq] at *
      omega

/-- Traverse the declaration graph once per file, even around import cycles. -/
def visit (deps : Imports) (seen : Paths) : List String → Paths
  | [] => seen
  | p::todo =>
    if seen.contains p then visit deps seen todo
    else visit deps (seen.insert p) (deps.getD p [] ++ todo)
termination_by work => (unseen deps.keys seen, work.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · rename_i fresh
    have bound := remaining deps.keys seen p fresh
    by_cases key : p ∈ deps
    · have count : 0 < deps.keys.count p := List.count_pos_iff.mpr (Std.HashMap.mem_keys.mpr key)
      apply Prod.Lex.left
      omega
    · rw [Std.HashMap.getD_eq_fallback key, List.nil_append]
      have count : deps.keys.count p = 0 := List.count_eq_zero.mpr (fun h => key (Std.HashMap.mem_keys.mp h))
      have eq : unseen deps.keys (seen.insert p) = unseen deps.keys seen := by omega
      rw [eq]
      exact Prod.Lex.right _ (Nat.lt_succ_self _)

end Reachable

def reachableFiles (deps : Reachable.Imports) (file : String) : Reachable.Paths :=
  Reachable.visit deps {} [file]

structure ImportPaths where
  direct : Reachable.Paths
  reachable : Thunk Reachable.Paths

def ImportPaths.contains (imports : ImportPaths) (path : String) : Bool :=
  imports.direct.contains path || imports.reachable.get.contains path

def ImportPaths.erase (imports : ImportPaths) (path : String) : ImportPaths :=
  ⟨imports.direct.erase path, imports.reachable.map (·.erase path)⟩

/-- Local and direct names need no graph walk. All other queries in
    the same file share the transitive closure. -/
def importsFor (deps : Reachable.Imports) (file : String) : ImportPaths :=
  ⟨.ofList (file :: deps.getD file []), Thunk.mk fun _ => reachableFiles deps file⟩

/-- Components have dependency-first indices. Every index from first to self
    is reachable. Earlier reachable indices, if any, start at low. -/
structure ExportSpan where
  low : Nat
  first : Nat
  self : Nat

/-- Extend the guaranteed interval only across adjacent or overlapping
    components. The lower bound includes every dependency. -/
@[inline] def ExportSpan.add (s child : ExportSpan) : ExportSpan :=
  {s with low := min s.low child.low,
          first := if s.first <= child.self + 1 then min s.first child.first else s.first}

structure PublicImports where
  edges : Reachable.Imports := {}
  spans : Std.HashMap String ExportSpan := {}

def PublicImports.ofOrder (edges : Reachable.Imports) (components : List (List String)) : PublicImports := Id.run do
  let mut spans : Std.HashMap String ExportSpan := {}
  for (group,i) in components.zipIdx do
    let children : List ExportSpan := (group.flatMap (edges.getD · [])).filterMap (fun p => spans[p]?)
    let ordered := children.mergeSort (fun a b => a.self >= b.self)
    let span := ordered.foldl ExportSpan.add ⟨i,i,i⟩
    for file in group do spans := spans.insert file span
  return {edges,spans}

/-- A gap has no shortcut. Check the actual edges without retaining a
    separate transitive closure for every caller or every provider. -/
def PublicImports.reexports (p : PublicImports) (deps : List String) (path : String) : Bool := Id.run do
  let some target := p.spans[path]? | return false
  let mut gaps := []
  for dep in deps do
    let some span := p.spans[dep]? | continue
    if span.low <= target.self && target.self <= span.self then
      if span.first <= target.self then return true
      gaps := dep :: gaps
  return !gaps.isEmpty && (Reachable.visit p.edges {} gaps).contains path

end Vive.Source
