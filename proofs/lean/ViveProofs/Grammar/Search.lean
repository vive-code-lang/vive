-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Derivation

/-! Search for a derivation by recording one tree per span of a named
production or repetition. Revisiting one during its own expansion uses
spans from earlier passes, so even nullable and left-recursive productions
can be explored. The independent checker establishes membership. -/

namespace ViveProofs.Grammar

deriving instance Hashable for Rule

private structure Candidate (α : Type) where
  tree : Tree
  /-- Prepend the tokens consumed along this span. -/
  prepend : List α → List α

private abbrev Spans (α : Type) := List (Nat × Candidate α)
private abbrev Site := Rule × Nat
private abbrev Productions := Std.HashMap String Rule

private structure Chart (α : Type) where
  found : Std.HashMap Site (Spans α) := {}
  visited : Std.HashSet Site := {}
  grew : Bool := false

private def remember (key : Site) (expand : StateM (Chart α) (Spans α)) :
    StateM (Chart α) (Spans α) := do
  let known := (← get).found.getD key []
  if (← get).visited.contains key then return known
  modify fun c => { c with visited := c.visited.insert key }
  let mut spans := known
  for (stop, tree) in ← expand do
    unless spans.any (·.1 == stop) do
      spans := (stop, tree) :: spans
  if spans.length != known.length then
    modify fun c => { c with found := c.found.insert key spans, grew := true }
  return spans

private def Spans.wrap (xs : Spans α) (f : Tree → Tree) : Spans α :=
  xs.map fun (stop, c) => (stop, { c with tree := f c.tree })

private def Spans.after (xs : Spans α) (first : Candidate α) (join : Tree → Tree → Tree) : Spans α :=
  xs.map fun (stop, next) => (stop, ⟨join first.tree next.tree, first.prepend ∘ next.prepend⟩)

private partial def visit (g : Productions) (v : Vocabulary α) (xs : Array (List (Nat × α)))
    (r : Rule) (start : Nat) : StateM (Chart α) (Spans α) := do
  let one := fun (matchesToken : α → Bool) =>
    (xs[start]?.getD []).filterMap fun (stop, x) =>
      if matchesToken x then some (stop, Candidate.mk .leaf (List.cons x)) else none
  let empty := (start, Candidate.mk .empty id)
  match r with
  | .literal s => return one (v.literal s)
  | .token t => return one (v.token t)
  | .ref n => remember (r, start) do
    match g[n]? with
    | none => return []
    | some body => return (← visit g v xs body start).wrap Tree.ref
  | .alt a b =>
    let left ← visit g v xs a start
    let right ← visit g v xs b start
    return left.wrap Tree.left ++ right.wrap Tree.right
  | .optional a => return empty :: (← visit g v xs a start).wrap Tree.some
  | .seq a b =>
    let mut spans := []
    for (mid, left) in ← visit g v xs a start do
      spans := ((← visit g v xs b mid).after left Tree.seq) ++ spans
    return spans
  | .many a => remember (r, start) do
    let mut spans := [empty]
    for (mid, first) in ← visit g v xs a start do
      spans := ((← visit g v xs r mid).after first Tree.more) ++ spans
    return spans

private partial def saturate (g : Productions) (v : Vocabulary α) (xs : Array (List (Nat × α))) (r : Rule)
    (chart : Chart α) : Option (Candidate α) :=
  let (spans, next) := (visit g v xs r 0).run chart
  match spans.lookup xs.size with
  | some t => some t
  | none => if next.grew then saturate g v xs r { found := next.found } else none

private def propose (g : Rules) (v : Vocabulary α) (r : Rule)
    (steps : Array (List (Nat × α))) : Option (Candidate α) :=
  let byName := g.foldr (fun (name, rule) table => table.insert name rule) ({} : Productions)
  saturate byName v steps r {}

/-- Propose a tree and a token path from position zero to `steps.size`.
    Each edge in `steps[i]` gives the successor position and one token.
    Paths sharing a rule and both endpoints share a chart entry. -/
def searchPath (g : Rules) (v : Vocabulary α) (r : Rule)
    (steps : Array (List (Nat × α))) : Option (Tree × List α) :=
  (propose g v r steps).map fun c => (c.tree, c.prepend [])

/-- Propose a witness for the whole input. Search is outside the proof of
    membership. The caller can submit the resulting tree to `check`. -/
def search (g : Rules) (v : Vocabulary α) (r : Rule) (tokens : List α) : Option Tree :=
  let steps := tokens.toArray.mapIdx fun i x => [(i + 1, x)]
  (propose g v r steps).map (·.tree)

end ViveProofs.Grammar
