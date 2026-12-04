-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Defined

/-!
# Reading fields and slice items from declared host values

An input or earlier response supplies the host record schema.
An element projection requires an actual successful presence
test. Its result has the declared element type, allowing the
next field or slice projection in a nested path.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results.HostValues

open Core.Reference (Value Slots)


open Marked (Atom Tape Test)

abbrev Granted (facts : Clause Atom) (tests : Marked.Facts) (f : Fact Atom) :=
  ∀ {θ env}, Clause.holds facts θ (Atom.value env) → Marked.Holds env tests → Fact.holds f θ (Atom.value env)

structure Member (facts : Clause Atom) (tests : Marked.Facts) (value : Atom) where
  table : Catalog
  form : Form
  known : Granted facts tests ⟨value,.host table form⟩

private def given (tests : Marked.Facts) (v : Atom) (facts : Clause Atom) : Option (Member facts tests v) :=
  let matches_ (f : Fact Atom) := match f.kind with | .host .. => decide (v = f.term) | _ => false
  match hit : facts.find? matches_ with
  | some ⟨t,.host table tag⟩ =>
    some ⟨table,tag,by
      have eq : v = t := by simpa [matches_] using List.find?_some hit
      subst t
      intro θ env h _
      exact h _ (List.mem_of_find?_eq_some hit)⟩
  | _ => none

private def member (p : Member facts tests base) (i : Nat) : Option (Member facts tests (.field (.deref base) i)) :=
  match p with
  | ⟨c,.record n,valid⟩ =>
    match a : columns c n with
    | none => none
    | some ts =>
      match b : ts[i]? with
      | none => none
      | some ty => some ⟨c,ty,by
        intro θ env h path
        obtain ⟨_,val,ok⟩ := valid h path
        obtain ⟨vs,v,rfl,get,result⟩ := ok.field a b
        exact ⟨v,by simp [Atom.value,val,get],result⟩⟩
  | _ => none

private def element (p : Member facts tests x) (y : Atom) : Option (Member facts tests (.element x y)) :=
  match p with
  | ⟨c,.slice t,valid⟩ =>
    if present : (Test.present (.element x y)).known tests = some true then
      some ⟨c,t,by
        intro θ env h path
        obtain ⟨_,val,ok⟩ := valid h path
        have yes := Test.known_sound path present
        rw [Test.present_value] at yes
        obtain ⟨v,seen⟩ := Option.isSome_iff_exists.mp (Option.some.inj yes)
        exact ⟨v,seen,ok.element val seen⟩⟩
    else none
  | _ => none

def project (facts : Clause Atom) (tests : Marked.Facts) (v : Atom) : Option (Member facts tests v) :=
  match given tests v facts with
  | some p => some p
  | none => match v with
    | .field (.deref x) i => (project facts tests x).bind (member · i)
    | .element x y => (project facts tests x).bind (element · y)
    | _ => none

private def changeCatalog (p : Member facts tests x) (c : Catalog) (t : Form) :
    Option (PLift (Granted facts tests ⟨x,.host c t⟩)) :=
  if yes : p.form = t ∧ Includes p.table c then some ⟨by
    intro θ env h path
    obtain ⟨_,val,ok⟩ := p.known h path
    exact ⟨_,val,yes.1 ▸ ok.restrict yes.2⟩⟩
  else none

private def scalar (p : Member facts tests x) (d : Domain) : Option (PLift (Granted facts tests ⟨x,.word d⟩)) :=
  match p with
  | ⟨_,.word,valid⟩ =>
    if broad : d = .word then some ⟨by
      intro θ env h path
      obtain ⟨_,val,shape⟩ := valid h path
      cases shape
      exact ⟨_,val,broad.symm ▸ Domain.contains_word _⟩⟩
    else none
  | ⟨_,.bit,valid⟩ =>
    if accepted : d = .word ∨ d = .boolean then some ⟨by
      intro θ env h path
      obtain ⟨_,val,shape⟩ := valid h path
      cases shape with
      | bit within => rcases accepted with rfl | rfl <;> first | exact ⟨_,val,within⟩ | exact ⟨_,val,Domain.contains_word _⟩⟩
    else none
  | _ => none

def infer (facts : Clause Atom) (tests : Marked.Facts) (f : Fact Atom) : Option (PLift (Granted facts tests f)) :=
  match f with
  | ⟨v,.host c t⟩ => (project facts tests v).bind (changeCatalog · c t)
  | ⟨v,.word d⟩ => (project facts tests v).bind (scalar · d)
  | _ => none

theorem infer_sound (found : (infer facts tests f).isSome) : Granted facts tests f :=
  ((infer facts tests f).get found).down

end Vive.Compiler.Correspondence.Lexical.Owned.Results.HostValues
