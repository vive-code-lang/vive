-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family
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

def environment (names values : Array String) := Std.HashMap.ofList (names.toList.zip values.toList)

def substitution (env : Std.HashMap String String) (name : String) :=
  if name.contains '{' then String.mk ((parts env name.toList).flatMap Segment.output)
  else env.getD name name

theorem bind_name (bindings : Std.HashMap String String) (name : String) :
    bindName bindings name = substitution bindings name := by
  unfold bindName substitution
  split
  · let seed : Frame.ExpandedRow := ⟨"",{number := 0}⟩
    change (Frame.Substitution.scan name bindings 0 0 seed).text = _
    rw [Diagnostics.Substitution.scan_eq]
    exact congrArg String.mk (Diagnostics.Substitution.fold_text (parts bindings name.toList) seed)
  · rfl

def copy (env : Std.HashMap String String) (removed : Nat) (t : Token) :=
  {t with text := substitution env t.text,column := t.column-removed}

def Instantiated (names values : Array String) (removed : Nat) (ts out : Array Token) :=
  ∃ template, Rejoin ts 0 template ∧ out.toList = template.map (copy (environment names values) removed)

theorem row_iff : bindRow names values removed (rowTemplate ts) = out ↔ Instantiated names values removed ts out := by
  have eq : (bindRow names values removed (rowTemplate ts)).toList =
      (rowTemplate ts).toList.map (copy (environment names values) removed) := by
    simp [bindRow,bind_name,copy,environment]
  constructor
  · rintro rfl
    exact ⟨_,source ts,eq⟩
  · rintro ⟨template,model,spelled⟩
    rw [model.unique (source ts)] at spelled
    exact Array.toList_inj.mp (eq.trans spelled.symm)

theorem Instantiated.origin (h : Instantiated names values removed ts out) (hit : t ∈ out.toList) :
    ∃ i j, i < j ∧ j ≤ ts.size ∧
      (∀ k, i ≤ k → k < j → ts[k]!.line = ts[i]!.line ∧ ts[k]!.column = ts[i]!.column + (spelling ts i k).length) ∧
      t = {ts[i]! with text := substitution (environment names values) (spelling ts i j),column := ts[i]!.column-removed} := by
  obtain ⟨template,trace,eq⟩ := h
  rw [eq] at hit
  obtain ⟨word,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨i,j,_,e⟩ := trace.member mem
  refine ⟨i,j,e.bounds.1,e.bounds.2,fun _ => e.position,?_⟩
  rw [e.origin]
  rfl

theorem Instantiated.bound (h : Instantiated names values removed ts out) : out.size ≤ ts.size := by
  rw [←row_iff.mpr h]
  simpa [bindRow] using Frame.rowTemplate_size ts

end ViveProofs.Parser.Layout.Template
