-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Closure

/-! The composite grammar changes one production. A logical
    declaration may also be an interval carrying a physical
    declaration from the linked storage grammar. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Rules Rule Symbol Dialect Closed)

def entry := "logical-declaration"
def cls := "CORE-DECLARATION"

def extend (name : String) (r : Rule) := if name = entry then Rule.alt r (.token cls) else r

def syntaxOf (g : Rules) : Rules := g.map (fun p => (p.1,extend p.1 p.2))

def dialect : Dialect := {Dialect.surface with classes := cls :: Dialect.surface.classes}

theorem names (g : Rules) : (syntaxOf g).map Prod.fst = g.map Prod.fst := by
  simp [syntaxOf,Function.comp_def]

theorem lookup (g : Rules) (name : String) :
    (syntaxOf g).lookup name = (g.lookup name).map (extend name) := by
  induction g with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨key,r⟩ := p
    by_cases e : name = key
    · subst key; simp [syntaxOf,List.lookup]
    · have apart : (name == key) = false := by simpa using e
      simpa [syntaxOf,List.lookup,apart] using ih

theorem unchanged (other : n ≠ entry) (found : g.lookup n = some r) : (syntaxOf g).lookup n = some r := by
  simp [lookup,found,extend,other]

theorem extended (found : g.lookup entry = some r) :
    (syntaxOf g).lookup entry = some (.alt r (.token cls)) := by
  simp [lookup,found,extend]

private theorem still (orig : Symbol.Declared ns s) : s.Declared ns dialect := by
  cases s
  · exact orig
  · exact List.mem_cons_of_mem _ orig

theorem closed (h : Closed g) : Closed (syntaxOf g) dialect := by
  refine ⟨by simpa [names] using h.unique,by simpa [names,dialect] using h.entry,?_⟩
  intro p member symbol valid
  obtain ⟨⟨n,r⟩,m,rfl⟩ := List.mem_map.mp member
  rw [names]
  change symbol ∈ (extend n r).symbols at valid
  unfold extend at valid
  split at valid
  · rcases List.mem_append.mp valid with prior | new
    · exact still (h.bodies _ m _ prior)
    · cases List.mem_singleton.mp new
      exact .head _
  · exact still (h.bodies _ m _ valid)

end ViveProofs.CoreSyntax.Composition
