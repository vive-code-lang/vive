-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Lemmas
import ViveProofs.Grammar.Chart.Paths
import ViveProofs.Grammar.Derivation

namespace ViveProofs.Grammar.Chart
open Std

private def byName (g : Rules) : HashMap String Rule :=
  g.foldr (fun (name, rule) t => t.insert name rule) {}

private theorem byName_lookup (g : Rules) (n : String) : (byName g)[n]? = g.lookup n := by
  induction g with
  | nil => simp [byName]
  | cons p ps ih =>
    rcases p with ⟨name,r⟩
    change ((byName ps).insert name r)[n]? = _
    by_cases h : name = n
    · simp [List.lookup_cons, h]
    · have rev : (n == name) = false := by simpa using Ne.symm h
      simp [HashMap.getElem?_insert, List.lookup_cons, h, rev, ih]

structure Input (α : Type) where
  rules : Rules
  vocab : Vocabulary α
  root : Rule
  steps : Steps α
  index : HashMap String Rule
  lookup : ∀ n, index[n]? = rules.lookup n

def input (g : Rules) (v : Vocabulary α) (r : Rule) (steps : Steps α) : Input α :=
  ⟨g, v, r, steps, byName g, byName_lookup g⟩

private def terms (r : Rule) : List Rule :=
  match r with
  | .seq a b | .alt a b => r :: (terms a ++ terms b)
  | .many a | .optional a => r :: terms a
  | _ => [r]

private theorem terms_self (r : Rule) : r ∈ terms r := by cases r <;> simp [terms]

def Input.forms (c : Input α) := terms c.root ++ c.rules.flatMap (terms ∘ Prod.snd)

/-- Site validity is inherited by each component and each referenced body. -/
def Form (c : Input α) (r : Rule) : Prop := terms r ⊆ c.forms

theorem Form.root (c : Input α) : Form c c.root := fun _ h => List.mem_append_left _ h

theorem Form.body (found : c.rules.lookup n = some r) : Form c r := by
  have exists_ (g : Rules) (hit : g.lookup n = some r) : (n,r) ∈ g := by
    induction g with
    | nil => simp at hit
    | cons p ps ih =>
      rcases p with ⟨k,v⟩
      by_cases eq : n = k
      · subst k
        cases Option.some.inj (by simpa using hit : some v = some r)
        exact .head _
      · have ne : (n == k) = false := by simpa using eq
        exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup_cons, ne] using hit))
  exact fun _ h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,exists_ _ found,h⟩)

theorem Form.seqL (h : Form c (.seq a b)) : Form c a :=
  fun _ m => h (List.mem_cons_of_mem _ (List.mem_append_left _ m))
theorem Form.seqR (h : Form c (.seq a b)) : Form c b :=
  fun _ m => h (List.mem_cons_of_mem _ (List.mem_append_right _ m))
theorem Form.altL (h : Form c (.alt a b)) : Form c a :=
  fun _ m => h (List.mem_cons_of_mem _ (List.mem_append_left _ m))
theorem Form.altR (h : Form c (.alt a b)) : Form c b :=
  fun _ m => h (List.mem_cons_of_mem _ (List.mem_append_right _ m))
theorem Form.many (h : Form c (.many a)) : Form c a := fun _ m => h (List.mem_cons_of_mem _ m)
theorem Form.opt (h : Form c (.optional a)) : Form c a := fun _ m => h (List.mem_cons_of_mem _ m)

abbrev Pos (c : Input α) := {i : Nat // i ∈ c.steps.positions}

def Pos.start (c : Input α) : Pos c := ⟨0, List.mem_cons_self⟩

structure Site (c : Input α) where
  term : Rule
  pos : Pos c
  form : Form c term

instance : DecidableEq (Site c) := fun x y =>
  decidable_of_iff (x.pos = y.pos ∧ x.term = y.term)
    ⟨by cases x; cases y; simp [and_comm], fun h => by cases h; simp⟩

instance : Hashable (Site c) := ⟨fun k => hash (k.term, k.pos.val)⟩

def initial (c : Input α) : Site c := ⟨c.root, Pos.start c, .root c⟩

theorem finite_sites (c : Input α) : ∃ sites : List (Site c), ∀ k, k ∈ sites := by
  classical
  let list (r : Rule) := if h : Form c r then
    c.steps.positions.attach.map fun i => Site.mk r i h
  else []
  refine ⟨c.forms.flatMap list, ?_⟩
  rintro ⟨r,i,form⟩
  refine List.mem_flatMap.mpr ⟨r, form (terms_self _), ?_⟩
  simp [list, form]

end ViveProofs.Grammar.Chart
