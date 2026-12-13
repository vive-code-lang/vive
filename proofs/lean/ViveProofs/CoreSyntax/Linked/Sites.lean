-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Inputs
import Vive.Source.FileNames

/-! Sparse lexical call origins preserve the ordered source rows. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Core (Line)
open Vive.Frontend (locatedLine)
open Vive.Source (Declaration)

/-- A header's worker grant never substitutes for the declaration's own
    peer authority. The two slots reach the frontend independently. -/
theorem delegate_origin (line : Line) (d : Declaration)
    (latest : d.callSites.back? = some (0,#[some file])) :
    let header := Vive.Frontend.locatedDelegate line d
    header.issuedIn = line.issuedIn ∧ header.issuers[1]?.join = some file := by
  unfold Vive.Frontend.locatedDelegate
  rw [latest]
  exact ⟨rfl,rfl⟩

def locatedRow (path : String) (d : Declaration) (i : Nat) (row : Vive.Source.Line) : Line :=
  {locatedLine path row with issuers := (d.callSites.toList.reverse.lookup i).getD #[]}

private theorem issue (sites : List (Nat × Array (Option String))) (rows : Array Line) (i : Nat) :
    (sites.foldl (fun lines (j,file) => lines.modify j fun l => {l with issuers := file}) rows)[i]? =
      rows[i]?.map (fun l => {l with issuers := (sites.reverse.lookup i).getD l.issuers}) := by
  rw [←List.reverse_reverse sites]
  generalize sites.reverse = ys
  induction ys with
  | nil => simp
  | cons site sites ih =>
    obtain ⟨j,file⟩ := site
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,Array.getElem?_modify,ih]
    by_cases hit : i = j
    · simp [hit,Function.comp_def]
    · have ne : (i == j) = false := by simp [hit]
      simp [ne,hit,Ne.symm hit,List.lookup]

/-- Every body row is kept in position. Each issued row carries its ordered grants. -/
def locatedBody (path : String) (d : Declaration) := d.body.mapIdx (locatedRow path d)

@[simp] theorem located_at (path : String) (d : Declaration) (i : Nat) :
    (locatedBody path d)[i]? = d.body[i]?.map (locatedRow path d i) := by
  simp [locatedBody,Array.getElem?_mapIdx]

theorem ordinary_body (path : String) (d : Declaration) (src : Vive.Source.Procedure) :
    (Vive.Frontend.Inputs.ordinary path d src).body = locatedBody path d := by
  apply Array.ext_getElem?
  intro i
  rw [located_at]
  simp only [Vive.Frontend.Inputs.ordinary,←Array.foldl_toList,issue]
  simp [Function.comp_def,locatedLine]
  rfl

open Vive.Source.FileNames in
theorem grants_at (calls : Vive.Surface.Frame.Callables) (targets : List String) (i : Nat) :
    (grants calls targets)[i]?.join =
      targets[i]?.bind (fun n => (privateTarget? calls n).map Prod.snd) := by
  let files := targets.map fun n => (privateTarget? calls n).map Prod.snd
  have at_ : files[i]?.join = targets[i]?.bind (fun n => (privateTarget? calls n).map Prod.snd) := by
    rw [show files = _ from rfl,List.getElem?_map]
    cases targets[i]? <;> rfl
  rw [←at_]
  change (if files.any Option.isSome then files.toArray else #[])[i]?.join = files[i]?.join
  split
  · simp
  · rename_i none_
    cases h : files[i]? <;> simp
    rename_i owner
    cases owner <;> try rfl
    exact (none_ (List.any_eq_true.mpr ⟨_,List.mem_of_getElem? h,rfl⟩)).elim

theorem target_issuer (ln : Line) (i : Nat) : (ln.forTarget i).issuedIn = ln.issuers[i]?.join := by
  unfold Line.issuedIn Line.forTarget
  cases ln.issuers[i]? <;> rfl

end ViveProofs.CoreSyntax.Linked

namespace ViveProofs.CoreSyntax.Linked.GrantRows
open Vive.Source (Line Declaration)
open Vive.Source.FileNames (grants issuedRows)

abbrev Grant := Nat × Array (Option String)

def selected (calls : Vive.Surface.Frame.Callables) (rows : Array Line) (i : Nat) : Option Grant :=
  rows[i]?.bind fun row =>
    let files := grants calls (Vive.Source.Targets.ofInstruction row.content)
    if files.isEmpty then none else some (i,files)

private theorem push (calls : Vive.Surface.Frame.Callables) (rows : Array Line) (i) (h : i < rows.size) (acc : Array Grant) :
    (if (grants calls (Vive.Source.Targets.ofInstruction rows[i].content)).isEmpty then pure (ForInStep.yield acc)
     else pure (ForInStep.yield (acc.push (i,grants calls (Vive.Source.Targets.ofInstruction rows[i].content))))) =
    (pure (ForInStep.yield ((selected calls rows i).elim acc acc.push)) : Id _) := by
  simp only [selected,Array.getElem?_eq_getElem h,Option.bind]
  split <;> rfl

/-- The sparse grant table appends exactly the issued rows in source order. -/
theorem ordered (calls : Vive.Surface.Frame.Callables) (d : Declaration) :
    let rows := if d.words.head? == some "bind" then #[{d.header with content := .text d.words}] else d.body
    (issuedRows calls d).toList = d.callSites.toList ++
      if calls.privateCalls.isEmpty && calls.tables.privateOrigins.isEmpty then []
      else (List.range rows.size).filterMap (selected calls rows) := by
  let rows := if d.words.head? == some "bind" then #[{d.header with content := .text d.words}] else d.body
  unfold issuedRows
  dsimp only
  by_cases empty : calls.privateCalls.isEmpty && calls.tables.privateOrigins.isEmpty
  · simp [empty,Id.run]
  simp only [empty,Bool.false_eq_true,↓reduceIte,Std.Range.forIn'_eq_forIn'_range',List.forIn'_pure_yield_eq_foldl,
    push,Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,Id.run,pure_bind]
  let append := fun (acc : Array Grant) i => (selected calls rows i).elim acc acc.push
  change ((List.range' 0 rows.size).attach.foldl (fun acc j => append acc j.1) d.callSites).toList =
    d.callSites.toList ++ (List.range rows.size).filterMap (selected calls rows)
  rw [List.foldl_attach,← List.range_eq_range']
  generalize d.callSites = prev
  generalize List.range rows.size = xs
  induction xs generalizing prev with
  | nil => simp
  | cons i rest ih =>
    rw [List.foldl_cons,ih,List.filterMap_cons]
    cases t : selected calls rows i <;> simp [append,t,Array.push_toList,List.append_assoc]

end ViveProofs.CoreSyntax.Linked.GrantRows
