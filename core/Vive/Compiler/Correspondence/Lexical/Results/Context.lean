-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Results.Computation
import Vive.Compiler.Correspondence.Lexical.Block

/-! The lexical environment keeps an ordered stack of typed bindings.
    Mutation changes the nearest binding and preserves the types of
    shadowed bindings. Only a declaration pushes a fresh local. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Results
abbrev Context := Scope Range

def Context.kind (c : Context) (k : Binding) := (c.lookup k).getD .any

def Context.params (ps : Named Shape) : Context := ps.map fun (s,d) => (.named s,.shape d)

def Context.fields (names : Bindings) (range : Range) : Context := names.map fun (s,p) => (.named s.text,range.project p)

def Context.count (name : String) (c : Context) : Context := (.named name,.any)::(.cursor,.any)::(.limit,.any)::c

inductive Ready : Context → Scope → Prop where
  | nil : Ready [] []
  | cons (fits : r.fits x) (rest : Ready c vars) : Ready ((key,r)::c) ((key,x)::vars)

namespace Ready

theorem lookup {c : Context} (ready : Ready c vars) (key : Binding) : (c.kind key).accepts (vars.lookup key) := by
  induction ready with
  | nil => trivial
  | @cons c vars k range x good _ ih =>
    by_cases same : key = k
    · subst k
      simpa [Context.kind,Range.accepts] using good
    · simpa [Context.kind,List.lookup,beq_eq_false_iff_ne.mpr same] using ih

theorem assign {c : Context} (ready : Ready c vars) (item : (c.kind key).fits x) : Ready c (vars.assign key x) := by
  induction ready with
  | nil => exact .nil
  | @cons c vars k range v good rest ih =>
    by_cases same : key = k
    · subst k
      simp [Scope.assign]
      exact .cons (by simpa [Context.kind] using item) rest
    · simp [Scope.assign,same]
      exact .cons good (ih (by simpa [Context.kind,List.lookup,beq_eq_false_iff_ne.mpr same] using item))

theorem pop (ready : Ready (k::c) vars) : Ready c vars.tail := by cases ready; assumption

theorem drop (ready : Ready (extra ++ c) vars) : Ready c (vars.drop extra.length) := by
  induction extra generalizing vars with
  | nil => exact ready
  | cons _ _ ih =>
    cases ready
    exact ih (by assumption)

theorem capture (ready : Ready c vars) (names : Bindings) {d : Range} (given : d.fits ws) :
    Ready (Context.fields names d ++ c) (names.capture ws ++ vars) := by
  induction names with
  | nil => exact ready
  | cons pair _ ih => cases pair; exact .cons (Range.field given _) ih

theorem params (read : parameters ps args = some vars) : Ready (Context.params ps) vars := by
  induction ps generalizing args vars with
  | nil => cases args <;> cases read; exact .nil
  | cons nd rest ih =>
    obtain ⟨n,d⟩ := nd
    simp only [parameters] at read
    split at read
    · rename_i ok
      obtain ⟨_,prior,rfl⟩ := Option.map_eq_some'.mp read
      exact .cons ok (ih prior)
    · cases read

end Ready

def Range.acceptsType (r : Range) (d : Shape) := r = .any ∨ r = .shape d

instance (r : Range) (d : Shape) : Decidable (r.acceptsType d) := by unfold Range.acceptsType; infer_instance

theorem Range.fits_type {r : Range} (fits : r.acceptsType d) (value : d.contains xs) : r.fits xs := by
  rcases fits with rfl|rfl
  · trivial
  · exact value

end Results

end Vive.Compiler.Correspondence.Lexical
