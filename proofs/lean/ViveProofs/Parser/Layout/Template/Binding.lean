-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Binding
import ViveProofs.Parser.Layout.Template.Reader
import ViveProofs.Diagnostics.Substitution.Columns

/-! Each bound static row is a copy of the token template under its
    own parameter environment. Interpolations use the existing
    lexical segment semantics of declaration substitution. A token
    inherits the first site of its complete pre-substitution spelling,
    translated by the enclosing indentation. -/
namespace ViveProofs.Parser.Layout.Template
open Vive.Surface
open Vive.Surface.Frame (rowTemplate bindName bindRow)
open Diagnostics.Substitution (parts Segment)

abbrev environment := Frame.Substitution.environment

def substitution (env : Std.HashMap String String) (name : String) :=
  if !name.contains '{' then env.getD name name
  else if Frame.privateName name then
    let base := name.takeWhile (· != '{')
    base ++ String.mk ((parts env (name.drop base.length).toList).flatMap Segment.output)
  else String.mk ((parts env name.toList).flatMap Segment.output)

theorem bind_name (bindings : Std.HashMap String String) (name : String) :
    bindName bindings name = substitution bindings name := by
  unfold bindName substitution
  split
  · rfl
  · split <;> simp only [Diagnostics.Substitution.text_eq,Diagnostics.Substitution.rendered]

def envAt (env : Std.HashMap String String) (ts : Array Token) (i : Nat) :=
  (Frame.rowEnvironments ts env)[i]?.getD env

def copy (env : Std.HashMap String String) (ts : Array Token) (removed i : Nat) (t : Token) :=
  let bound := envAt env ts i
  let column := t.column-removed
  match t.role with
  | .member key =>
    match Frame.memberBinding? bound key with
    | none => {t with column}
    | some text => {t with column,text,role := .ordinary}
  | _ =>
    let text := if Frame.memberSite ts i && !t.text.contains '{' then
        (Frame.memberBinding? bound t.text).getD t.text
      else substitution bound t.text
    {t with column,text}

/-- In a bare member position, a row supplies an alias exactly when
    the selected cell can spell a member. Other cells keep the name. -/
theorem member_bound (ts : Array Token) (i : Nat) (role : t.role = .ordinary)
    (site : Frame.memberSite ts i) (bare : t.text.contains '{' = false)
    (bound : (envAt env ts i)[t.text]? = some value) :
    (copy env ts removed i t).text = if Frame.memberSpelling value then value else t.text := by
  cases h : Frame.memberSpelling value <;>
    simp [copy,role,site,bare,Frame.memberBinding?,bound,Option.filter,h]

/-- An interpolation asks for the cell explicitly in every position. -/
theorem explicit_name (role : t.role = .ordinary) (hole : t.text.contains '{') :
    (copy env ts removed i t).text = substitution (envAt env ts i) t.text := by
  simp [copy,role,hole]

def Instantiated (names values : Array String) (removed : Nat) (ts out : Array Token) :=
  ∃ template, Rejoin ts 0 template ∧
    out.toList = template.mapIdx (copy (environment names values) template.toArray removed)

theorem row_iff : bindRow names values removed (rowTemplate ts) = out ↔ Instantiated names values removed ts out := by
  have eq : (bindRow names values removed (rowTemplate ts)).toList =
      (rowTemplate ts).toList.mapIdx (copy (environment names values) (rowTemplate ts) removed) := by
    simp only [bindRow,Array.toList_mapIdx,Frame.bindAt,bind_name]
    rfl
  constructor
  · rintro rfl
    exact ⟨_,source ts,by simpa using eq⟩
  · rintro ⟨template,model,spelled⟩
    rw [model.unique (source ts),Array.toArray_toList] at spelled
    exact Array.toList_inj.mp (eq.trans spelled.symm)

theorem Instantiated.origin (h : Instantiated names values removed ts out) (hit : t ∈ out.toList) :
    ∃ i j k, i < j ∧ j ≤ ts.size ∧ k < (rowTemplate ts).size ∧
      (∀ a, i ≤ a → a < j → ts[a]!.line = ts[i]!.line ∧ ts[a]!.column = ts[i]!.column + extent ts i a) ∧
      t = copy (environment names values) (rowTemplate ts) removed k
        {ts[i]! with text := spelling ts i j, width := ts[i]!.widthThrough ts[j-1]!} := by
  obtain ⟨template,trace,eq⟩ := h
  have arrived := trace.unique (source ts)
  subst template
  rw [eq,Array.toArray_toList] at hit
  obtain ⟨k,inside,rfl⟩ := List.mem_mapIdx.mp hit
  obtain ⟨i,j,_,e⟩ := trace.member (List.getElem_mem inside)
  refine ⟨i,j,k,e.bounds.1,e.bounds.2,by simpa using inside,fun _ => e.position,?_⟩
  rw [e.origin]

theorem Instantiated.bound (h : Instantiated names values removed ts out) : out.size ≤ ts.size := by
  rw [←row_iff.mpr h]
  simpa [bindRow] using Frame.rowTemplate_size ts

end ViveProofs.Parser.Layout.Template
