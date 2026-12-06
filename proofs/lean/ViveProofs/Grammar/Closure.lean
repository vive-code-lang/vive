-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Derivation

namespace ViveProofs.Grammar

/-- Categories supplied by Surface lexing and indentation. -/
def lexicalClasses : List String :=
  ["IDENT", "INT", "FLOAT", "STRING", "BYTE-STRING", "CORE-NAME", "C-BASE", "GROUP-NAME", "GROUP-TAIL", "FRAGMENT-TOKEN", "NEWLINE", "INDENT", "DEDENT"]

/-- The entry production and lexical classes of a published grammar. -/
structure Dialect where
  root : String
  classes : List String

def Dialect.surface : Dialect := ⟨"program", lexicalClasses⟩

inductive Symbol where
  | production (name : String)
  | lexical (kind : String)
  deriving DecidableEq

/-- Names in the body of a production, including under optional terms and
    repetitions. Quoted terminals never require a declaration. -/
def Rule.symbols : Rule → List Symbol
  | .literal _ => []
  | .ref n => [.production n]
  | .token n => [.lexical n]
  | .seq a b | .alt a b => a.symbols ++ b.symbols
  | .optional t | .many t => t.symbols

def Symbol.Declared (names : List String) (s : Symbol) (dialect : Dialect := .surface) : Prop :=
  match s with
  | .production n => n ∈ names
  | .lexical n => n ∈ dialect.classes

instance (names : List String) (s : Symbol) (dialect : Dialect) : Decidable (s.Declared names dialect) := by
  cases s <;> unfold Symbol.Declared <;> infer_instance

private abbrev Bodies (rules : Rules) (names : List String) (dialect : Dialect) :=
  ∀ p ∈ rules, ∀ s ∈ p.2.symbols, s.Declared names dialect

/-- The complete grammar has a unique definition for the entry and every
    referenced production. This permits mutually recursive definitions. -/
structure Closed (rules : Rules) (dialect : Dialect := .surface) : Prop where
  unique : (rules.map Prod.fst).Nodup
  entry : dialect.root ∈ rules.map Prod.fst
  bodies : Bodies rules (rules.map Prod.fst) dialect

instance (rules : Rules) (dialect : Dialect) : Decidable (Closed rules dialect) :=
  let names := rules.map Prod.fst
  decidable_of_iff (names.Nodup ∧ dialect.root ∈ names ∧ Bodies rules names dialect)
    ⟨fun ⟨u,e,b⟩ => ⟨u,e,b⟩, fun h => ⟨h.unique,h.entry,h.bodies⟩⟩

/-- The first-match lookup used while expanding a reference selects its
    unique declared body. -/
theorem Closed.lookup_iff (h : Closed rules dialect) :
    rules.lookup n = some term ↔ (n,term) ∈ rules := by
  have unique := h.unique
  clear h
  induction rules with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨k,v⟩
    simp only [List.map_cons, List.nodup_cons] at unique
    by_cases eq : n = k
    · subst n
      have absent : (k,term) ∉ ps := fun hit => unique.1 (List.mem_map.mpr ⟨_,hit,rfl⟩)
      simp [List.lookup_cons, absent, eq_comm]
    · have ne : (n == k) = false := by simpa using eq
      simpa [List.lookup_cons, eq, ne] using ih unique.2

theorem Closed.reference (h : Closed rules dialect) (member : (k,body) ∈ rules)
    (ref : Symbol.production n ∈ body.symbols) :
    ∃ term, rules.lookup n = some term := by
  obtain ⟨⟨_,term⟩, hit, rfl⟩ := List.mem_map.mp (h.bodies _ member _ ref)
  exact ⟨term, h.lookup_iff.mpr hit⟩

/-- A larger table keeps the first definition of each existing name. -/
def Retains (original extended : Rules) : Prop :=
  ∀ name body, (name, body) ∈ original → extended.lookup name = some body

instance : Decidable (Retains original extended) := decidable_of_iff
  (∀ p ∈ original, extended.lookup p.1 = some p.2)
  ⟨fun h n r m => h (n,r) m,fun h _ m => h _ _ m⟩

private def Bound (g : Rules) (symbols : List Symbol) :=
  ∀ n, Symbol.production n ∈ symbols → n ∈ g.map Prod.fst

private theorem Bound.left (h : Bound g (xs ++ ys)) : Bound g xs :=
  fun n mem => h n (List.mem_append_left ys mem)

private theorem Bound.right (h : Bound g (xs ++ ys)) : Bound g ys :=
  fun n mem => h n (List.mem_append_right xs mem)

private theorem transport (closed : Closed scope dialect)
    (fromTable : Retains scope table) (toTable : Retains scope target)
    (d : Derives table v r xs) (bound : Bound scope r.symbols) : Derives target v r xs := by
  induction d with
  | literal h => exact .literal h
  | token h => exact .token h
  | @ref name body xs found _ ih =>
    have inside := bound name (by simp [Rule.symbols])
    obtain ⟨⟨k, rhs⟩, mem, key⟩ := List.mem_map.mp inside
    change k = name at key
    subst k
    have same := fromTable name rhs mem
    cases Option.some.inj (same.symm.trans found)
    exact .ref (toTable _ _ mem) (ih (fun n ref => closed.bodies _ mem (.production n) ref))
  | seq _ _ l r => exact .seq (l bound.left) (r bound.right)
  | left _ ih => exact .left (ih bound.left)
  | right _ ih => exact .right (ih bound.right)
  | absent => exact .absent
  | present _ ih => exact .present (ih bound)
  | nil => exact .nil
  | more _ _ l r => exact .more (l bound) (r bound)

/-- With a shared vocabulary, extending a closed grammar while retaining
    each definition preserves the exact language of every original entry,
    including `program`. Keyword reservation is part of the vocabulary. -/
theorem Closed.entry_congr (closed : Closed original dialect) (retains : Retains original extended)
    (name : String) (inside : name ∈ original.map Prod.fst) (v : Vocabulary α) (xs : List α) :
    Derives original v (.ref name) xs ↔ Derives extended v (.ref name) xs := by
  have same : Retains original original := fun _ _ mem => closed.lookup_iff.mpr mem
  have bound : Bound original (Rule.ref name).symbols := by simpa [Bound, Rule.symbols] using inside
  exact ⟨fun d => transport closed same retains d bound, fun d => transport closed retains same d bound⟩

end ViveProofs.Grammar
