-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Derivation

/-! Search for a derivation by recording one tree per span of a named
production or repetition. Revisiting one during its own expansion uses
spans from earlier passes, so even nullable and left-recursive productions
can be explored. The independent checker establishes membership. -/

namespace ViveProofs.Grammar

deriving instance Hashable for Rule

private abbrev Spans := List (Nat × Tree)
private abbrev Site := Rule × Nat
private abbrev Productions := Std.HashMap String Rule

private structure Chart where
  found : Std.HashMap Site Spans := {}
  visited : Std.HashSet Site := {}
  grew : Bool := false

private def remember (key : Site) (expand : StateM Chart Spans) : StateM Chart Spans := do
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

private def Spans.wrap (xs : Spans) (f : Tree → Tree) : Spans :=
  xs.map fun (stop, tree) => (stop, f tree)

private partial def visit (g : Productions) (v : Vocabulary α) (xs : Array α)
    (r : Rule) (start : Nat) : StateM Chart Spans := do
  let one := fun (matchesToken : α → Bool) =>
    if xs[start]?.any matchesToken then [(start + 1, Tree.leaf)] else []
  let empty := (start, Tree.empty)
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
      spans := ((← visit g v xs b mid).wrap (Tree.seq left)) ++ spans
    return spans
  | .many a => remember (r, start) do
    let mut spans := [empty]
    for (mid, first) in ← visit g v xs a start do
      spans := ((← visit g v xs r mid).wrap (Tree.more first)) ++ spans
    return spans

private partial def saturate (g : Productions) (v : Vocabulary α) (xs : Array α) (r : Rule)
    (chart : Chart) : Option Tree :=
  let (spans, next) := (visit g v xs r 0).run chart
  match spans.lookup xs.size with
  | some t => some t
  | none => if next.grew then saturate g v xs r { found := next.found } else none

/-- Propose a witness for the whole input. Search is outside the proof of
    membership. The caller can submit the resulting tree to `check`. -/
def search (g : Rules) (v : Vocabulary α) (r : Rule) (tokens : List α) : Option Tree :=
  let byName := g.foldr (fun (name, rule) table => table.insert name rule) ({} : Productions)
  saturate byName v tokens.toArray r {}

end ViveProofs.Grammar
