-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Search
import ViveProofs.CoreSyntax.Composition.Extension
import ViveProofs.Grammar.Shapes

/-! The maintained logical program consists of one or more
    declarations. A composite derivation keeps that same outer
    production and its role within the original program. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Derives Vocabulary Rule Rules Grants grants grants_sound)
open Grammar.Rule (many seq ref)

def empty : Vocabulary Unit := ⟨fun _ _ => false,fun _ _ => false⟩

theorem nullable {v : Vocabulary α} (d : Derives g v r []) : Derives g empty r [] := by
  generalize eq : ([] : List α) = xs at d
  induction d with
  | literal _ | token _ => contradiction
  | ref name _ ih => exact .ref name (ih eq)
  | seq _ _ ih jh =>
    obtain ⟨a,b⟩ := List.append_eq_nil_iff.mp eq.symm
    exact .seq (ih a.symm) (jh b.symm)
  | left _ ih => exact .left (ih eq)
  | right _ ih => exact .right (ih eq)
  | absent => exact .absent
  | present _ ih => exact .present (ih eq)
  | nil | more _ _ _ _ => exact .nil

theorem concat (first : Derives g v (many r) xs) (rest : Derives g v (many r) ys) :
    Derives g v (many r) (xs ++ ys) := by
  generalize eq : many r = k at first
  induction first <;> cases eq
  case nil => exact rest
  case more d _ _ ih => simpa using Derives.more d (ih rfl)

def series (r : Rule) := seq r (many r)

theorem nonempty (first : Derives g v (series r) xs) (rest : Derives g v (many r) ys) :
    Derives g v (series r) (xs ++ ys) := by
  cases first with
  | seq h t => simpa [series] using Derives.seq h (concat t rest)

theorem erase (ok : Derives g v (series r) xs) : Derives g v (many r) xs := by
  cases ok with | seq h t => exact .more h t

def sequence_ := series (ref entry)

def namedProgram := seq (many (ref entry)) (seq (ref "module-header") (many (ref entry)))

structure Envelope (g : Rules) : Prop where
  declared : (g.lookup entry).isSome
  body : g.lookup "logical-program" = some sequence_
  occupied : ¬ Grammar.Derives (syntaxOf g) empty (ref "program") []
  root : Grants (syntaxOf g) "program" (ref "logical-program")
  named : Grants (syntaxOf g) "program" namedProgram

def envelope (g : Rules) : Except String (PLift (Envelope g)) :=
  if h : (g.lookup entry).isSome ∧ g.lookup "logical-program" = some sequence_ ∧
      ¬ Grammar.Derives (syntaxOf g) empty (ref "program") [] ∧
      grants (syntaxOf g) "program" (ref "logical-program") ∧ grants (syntaxOf g) "program" namedProgram then
    .ok ⟨h.1,h.2.1,h.2.2.1,grants_sound h.2.2.2.1,grants_sound h.2.2.2.2⟩
  else .error "expected a Surface program with declarations or a module header"

theorem Envelope.outer (h : Envelope g) : (syntaxOf g).lookup "logical-program" = some sequence_ :=
  unchanged (by decide) h.body

end ViveProofs.CoreSyntax.Composition
