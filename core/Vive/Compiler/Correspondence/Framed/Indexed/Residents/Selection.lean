-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Borrow

/-! Interpret a nested resident selection in its original logical
    value. Each step picks a collection element, then follows its
    declared fields in order through the enclosing product. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Residents
open Core Reference
open FrameOccupancy.Composition (resident)

variable {names : List String} {target : Ty}

def Field (rs : List Record) (origin : LayoutSite) (ty : Ty) (row : Reference.Value)
    (fields : List String) (child : Ty) (val : Reference.Value) :=
  ∃ ids, FieldLoan.Layout rs origin ty fields ids child ∧ readFields row ids = .ok val

theorem Field.declared (f : Field rs file ty row names leaf item) : FieldLoan.Selects rs file ty names row item := by
  obtain ⟨_,route,read⟩ := f
  exact route.selects read

private theorem sameLayout (x : FieldLoan.Layout rs file ty names ids child) (y : FieldLoan.Layout rs file ty names js target) :
    ids = js ∧ child = target := by
  induction x generalizing js target with
  | root => cases y; exact ⟨rfl,rfl⟩
  | field step _ ih =>
    cases y with
    | field other rest =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (step.lookup.symm.trans other.lookup))
      obtain ⟨rfl,same⟩ := ih rest
      exact ⟨rfl,same⟩

theorem Field.unique (x : Field rs file ty row fields leaf item) (y : Field rs file ty row fields other val) :
    leaf = other ∧ item = val := by
  obtain ⟨_,a,read⟩ := x
  obtain ⟨_,b,hit⟩ := y
  obtain ⟨rfl,same⟩ := sameLayout a b
  exact ⟨same,Except.ok.inj (read.symm.trans hit)⟩

theorem Layout.selected {p : Frame.Order.Program} {q : CheckedProc} (layout : Layout p q row names path leaf)
    (carrier : liveAt slots src = .ok (.reference v)) (get : readPlace slots src path = .ok x) :
    Field p.graph.records q.decl.layoutSite row v names leaf x := by
  obtain ⟨mode,ordinals⟩ := FieldLoan.Layout.of_resolve layout
  change path.indirect = true at mode
  refine ⟨_,ordinals,?_⟩
  simpa [readPlace,readRoot,mode,carrier,bind,Except.bind,pure,Except.pure] using get

abbrev Selector := Nat × List String

def Picks (rs : List Record) (origin : LayoutSite) (ty : Ty) (carrier : Reference.Value) (x : Selector)
    (next : Ty) (value : Reference.Value) :=
  ∃ t row, element ty = some t ∧ resident carrier x.1 = some row ∧ Field rs origin t row x.2 next value

theorem Picks.unique (a : Picks rs file ty parent label child v) (b : Picks rs file ty parent label leaf u) :
    child = leaf ∧ v = u := by
  obtain ⟨t,row,ty,hit,fields⟩ := a
  obtain ⟨_,_,sub,get,other⟩ := b
  cases Option.some.inj (ty.symm.trans sub)
  cases Option.some.inj (hit.symm.trans get)
  exact fields.unique other

inductive Selects (rs : List Record) (file : LayoutSite) : Ty → Reference.Value → List Selector → Ty → Reference.Value → Prop
  | done : Selects rs file t x [] t x
  | step (picked : Picks rs file ty x label child v) (rest : Selects rs file child v xs leaf out) :
      Selects rs file ty x (label::xs) leaf out

theorem Selects.unique (path : Selects rs file ty parent fields leaf x) (other : Selects rs file ty parent fields target y) :
    leaf = target ∧ x = y := by
  induction path generalizing target y with
  | done => cases other; exact ⟨rfl,rfl⟩
  | step head _ ih =>
    cases other with
    | step next tail_ =>
      obtain ⟨rfl,rfl⟩ := head.unique next
      exact ih tail_

end Vive.Compiler.Correspondence.Framed.Indexed.Residents
