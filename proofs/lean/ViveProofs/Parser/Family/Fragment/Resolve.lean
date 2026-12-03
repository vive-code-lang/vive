-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Fragment
import ViveProofs.Parser.Family.Directive.Copied
import ViveProofs.Parser.Family.Named.Source

/-! Fragment calls resolve in the prepared family environment.
    Recursion compares names on the enclosing path. Errors map
    to the use site's original file, line and column. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies)
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Surface.Frame.FamilyFragment
open Vive.Core.Result (bind_ok)

namespace Fragment

def Invokes (r : ExpandedRow) := Directive.Invocation r.text.toList

theorem invokes_iff : invokes r ↔ Invokes r := Directive.invokes_row _

def Application (path : String) (fs : DeclarationFamilies) (row : ExpandedRow) (u : Use) :=
  Declared.Document (Declared.UseSpec fs true) (file path row) row.text row.origin.number u

def Call (path : String) (fs : DeclarationFamilies) (row : ExpandedRow) (active : List String) (u : Use) :=
  Application path fs row u ∧ u.name ∉ active

def cycle (path : String) (r : ExpandedRow) (name : String) :=
  let col := r.origin.column ((indentation r).length+1)
  let code := "S_SYNTAX"
  let msg := s!"recursive statement fragment '{name}'"
  s!"{file path r}:{r.origin.number}:{col}: {code}: {msg}"

def Refused (path : String) (fs : DeclarationFamilies) (r : ExpandedRow) (active : List String) (msg : String) :=
  (∃ e, application (file path r) r.text r.origin.number fs true = .error e ∧ locate path r e = msg) ∨
  (∃ u, Application path fs r u ∧ u.name ∈ active ∧ cycle path r u.name = msg)

private theorem infer_eq {row : ExpandedRow} (hit : application (file path row) row.text row.origin.number fs true = .ok u) :
    resolve path fs row active = if u.name ∈ active then .error (cycle path row u.name) else .ok u := by
  simp only [resolve,hit,Except.mapError,bind,Except.bind,List.contains_iff_mem,Vive.Surface.failAt]
  split <;> rfl

theorem resolve_iff : resolve path fs row active = .ok u ↔ Call path fs row active u := by
  unfold Call Application
  simp only [←Declared.application_iff]
  cases hit : application (file path row) row.text row.origin.number fs true with
  | error _ => simp [resolve,hit,Except.mapError,bind,Except.bind]
  | ok use => rw [infer_eq hit]; split <;> simp_all <;> rintro rfl <;> assumption

theorem refused_iff : resolve path fs row active = .error msg ↔ Refused path fs row active msg := by
  unfold Refused Application
  simp only [←Declared.application_iff]
  cases hit : application (file path row) row.text row.origin.number fs true with
  | error _ => simp [resolve,hit,Except.mapError,bind,Except.bind]
  | ok use => rw [infer_eq hit]; split <;> simp_all

theorem Call.resolved (h : Call path fs row active u) : fs[u.name]? = some u.family ∧ u.family.statements :=
  Declared.Document.resolves h.1

theorem Call.unique (h : Call path fs row active u) (k : Call path fs row active v) : u = v :=
  Except.ok.inj ((resolve_iff.mpr h).symm.trans (resolve_iff.mpr k))

end Fragment

end ViveProofs.Parser.Family
