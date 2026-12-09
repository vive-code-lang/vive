-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Fragment
import ViveProofs.Parser.Family.Directive.Copied
import ViveProofs.Parser.Family.Named.Source

/-! Fragment calls resolve in the prepared family environment.
    Recursion compares names on the enclosing path. Errors map
    to the use site's original file, line and column. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies)
open Vive.Surface.Frame.DeclarationFamily (Use invoke)
open Vive.Surface.Frame.FamilyFragment
open Vive.Core.Result (bind_ok)

namespace Fragment

def Invokes (r : ExpandedRow) := Directive.Invocation r.text.toList

theorem invokes_iff : invokes r ↔ Invokes r := Directive.invokes_row _

def Requested (r : ExpandedRow) := Invokes r ∨ candidate r

def Called (r : ExpandedRow) (a : Active) := Invokes r ∨ ((a.permit r).isSome ∧ candidate r)

theorem Called.requested (h : Called r a) : Requested r := h.imp_right And.right

theorem calls_iff : calls r a ↔ Called r a := by simp [calls,Called,invokes_iff]

@[simp] theorem scoped_name (u : Use) : (u.scoped n active).name = u.name := by
  unfold Use.scoped
  dsimp only
  split <;> rfl

@[simp] theorem scoped_family (u : Use) : (u.scoped n active).family = u.family := by
  unfold Use.scoped
  dsimp only
  split <;> rfl

theorem completed_no_defaults (u : Use) (h : u.omitted = []) : u.completed = u := by
  cases u
  simp_all [Use.completed, Vive.Surface.Frame.DeclarationFamily.scopedArguments, Id.run]

abbrev Context := Vive.Surface.Frame.FamilyPass.Prepared

def scopedIn (ctx : Context) (raw : Use) (n : Nat) (active : Active) : Use :=
  {(raw.scoped n active).completed with books := ctx.books}

@[simp] theorem scopedIn_name (raw : Use) : (scopedIn fs raw n active).name = raw.name := scoped_name raw
@[simp] theorem scopedIn_family (raw : Use) : (scopedIn fs raw n active).family = raw.family := scoped_family raw

def Application (path : String) (fs : Context) (r : ExpandedRow) (active : Active) (u : Use) :=
  ∃ raw, Declared.Document (Declared.Application (Declared.origin r) fs.families true) (file path r) r.text r.origin.number raw ∧
    u = scopedIn fs raw r.origin.number active

def Call (path : String) (fs : Context) (row : ExpandedRow) (active : Active) (u : Use) :=
  Application path fs row active u ∧ u.name ∉ active.parents.map Prod.fst

def cycle (path : String) (r : ExpandedRow) (name : String) :=
  let col := r.origin.column ((indentation r).length+1)
  let code := "S_SYNTAX"
  let msg := s!"recursive statement fragment '{name}'"
  s!"{file path r}:{r.origin.number}:{col}: {code}: {msg}"

def Refused (path : String) (fs : Context) (r : ExpandedRow) (active : Active) (msg : String) :=
  (∃ e, invoke (file path r) r fs.families = .error e ∧ locate path r e = msg) ∨
  (∃ u, Application path fs r active u ∧ u.name ∈ active.parents.map Prod.fst ∧ cycle path r u.name = msg)

private theorem infer_eq {fs : Context} {row : ExpandedRow} (hit : invoke (file path row) row fs.families = .ok u) :
    resolve path fs row active =
      if u.name ∈ active.parents.map Prod.fst then .error (cycle path row u.name) else .ok (scopedIn fs u row.origin.number active) := by
  simp only [resolve,hit,Except.mapError,bind,Except.bind,List.any_eq_true,beq_iff_eq,List.mem_map,Vive.Surface.failAt]
  split <;> rfl

theorem resolve_iff : resolve path fs row active = .ok u ↔ Call path fs row active u := by
  unfold Call Application
  simp only [←Declared.invocation_iff]
  cases hit : invoke (file path row) row fs.families with
  | error _ => simp [resolve,hit,Except.mapError,bind,Except.bind]
  | ok use =>
    rw [infer_eq hit]
    by_cases same : u = scopedIn fs use row.origin.number active
    · subst u; split <;> simp_all
    · split <;> simp_all [Ne.symm same]

theorem refused_iff : resolve path fs row active = .error msg ↔ Refused path fs row active msg := by
  unfold Refused Application
  simp only [←Declared.invocation_iff]
  cases hit : invoke (file path row) row fs.families with
  | error _ => simp [resolve,hit,Except.mapError,bind,Except.bind]
  | ok use => rw [infer_eq hit]; split <;> simp_all

theorem Call.resolved (h : Call path fs row active u) : fs.families.lookup? u.name = some u.family ∧ u.family.statements := by
  obtain ⟨raw,hit,rfl⟩ := h.1
  simpa using hit.resolves

theorem Call.collections (h : Call path fs row active u) : u.books = fs.books := by
  obtain ⟨raw,_,rfl⟩ := h.1
  rfl

theorem Call.unique (h : Call path fs row active u) (k : Call path fs row active v) : u = v :=
  Except.ok.inj ((resolve_iff.mpr h).symm.trans (resolve_iff.mpr k))

end Fragment

end ViveProofs.Parser.Family
