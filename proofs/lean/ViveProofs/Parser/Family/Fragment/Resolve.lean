-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Fragment
import ViveProofs.Parser.Family.Directive.Copied
import ViveProofs.Parser.Family.Named.Source

/-! Fragment calls resolve in the prepared family environment.
    Recursion compares definition sites on the enclosing path. Errors map
    to the use site's original file, line and column. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies)
open Vive.Surface.Frame.DeclarationFamily (Use invoke)
open Vive.Surface.Frame.FamilyFragment
open Vive.Core.Result (bind_ok)

namespace Fragment

def Invokes (r : ExpandedRow) := ¬r.origin.role.isOperand ∧ Directive.Invocation r.text.toList

theorem invokes_iff : invokes r ↔ Invokes r := by
  simp [invokes,Invokes,Directive.invokes_row]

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
  simp_all [Use.completed]

abbrev Context := Vive.Surface.Frame.FamilyPass.Prepared

def scopedIn (ctx : Context) (raw : Use) (n : Nat) (active : Active) : Use :=
  let issued := raw.scoped n active
  let ready := if raw.family.immediate then issued else issued.completed
  {ready with books := ctx.books}

@[simp] theorem scopedIn_name (raw : Use) : (scopedIn fs raw n active).name = raw.name := by
  unfold scopedIn
  split <;> exact scoped_name raw

@[simp] theorem scopedIn_family (raw : Use) : (scopedIn fs raw n active).family = raw.family := by
  unfold scopedIn
  split <;> exact scoped_family raw

def selectedIn (path : String) (fs : Context) (r : ExpandedRow) (active : Active) (raw : Use) :=
  (scopedIn fs raw r.origin.number active).resolveInputs fs.families fs.books path r.origin.number (file path r)

theorem selected_family (h : selectedIn path fs r active raw = .ok u) : u.family = raw.family := by
  rw [Declared.resolved_inputs h]
  simpa only using scopedIn_family (fs:=fs) (n:=r.origin.number) (active:=active) raw

def Application (path : String) (fs : Context) (r : ExpandedRow) (active : Active) (u : Use) :=
  ∃ raw, Declared.Document (Declared.Application (Declared.origin r) fs.families true) path r.text r.origin.number raw ∧
    selectedIn path fs r active raw = .ok u

def Call (path : String) (fs : Context) (row : ExpandedRow) (active : Active) (u : Use) :=
  Application path fs row active u ∧ u.family.definitionId ∉ active.parents.map Prod.fst ∧
    (u.family.assembly → active.assembly)

def wrongKind (path : String) (r : ExpandedRow) :=
  let col := r.origin.column ((indentation r).length+1)
  let code := "S_SYNTAX"
  let msg := "expand an asm fragment inside an assembly declaration"
  s!"{file path r}:{r.origin.number}:{col}: {code}: {msg}"

def cycle (path : String) (r : ExpandedRow) (name : String) :=
  let col := r.origin.column ((indentation r).length+1)
  let code := "S_SYNTAX"
  let msg := s!"recursive statement fragment '{name}'"
  s!"{file path r}:{r.origin.number}:{col}: {code}: {msg}"

def Refused (path : String) (fs : Context) (r : ExpandedRow) (active : Active) (msg : String) :=
  (∃ e, invoke path r fs.families = .error e ∧ locate path r e = msg) ∨
  ∃ raw, Declared.Document (Declared.Application (Declared.origin r) fs.families true) path r.text r.origin.number raw ∧
    if raw.family.assembly && !active.assembly then wrongKind path r = msg
    else if raw.family.definitionId ∈ active.parents.map Prod.fst then cycle path r raw.name = msg
    else selectedIn path fs r active raw = .error msg

private theorem infer_eq {fs : Context} {row : ExpandedRow} (hit : invoke path row fs.families = .ok u) :
    resolve path fs row active =
      if u.family.assembly && !active.assembly then .error (wrongKind path row)
      else if u.family.definitionId ∈ active.parents.map Prod.fst then .error (cycle path row u.name) else selectedIn path fs row active u := by
  simp only [resolve,hit,Except.mapError,bind,Except.bind,List.any_eq_true,beq_iff_eq,List.mem_map,Vive.Surface.failAt]
  split <;> first | rfl | split <;> rfl

theorem resolve_iff : resolve path fs row active = .ok u ↔ Call path fs row active u := by
  unfold Call Application
  simp only [←Declared.invocation_iff]
  cases hit : invoke path row fs.families with
  | error _ => simp [resolve,hit,Except.mapError,bind,Except.bind]
  | ok use =>
    rw [infer_eq hit]
    by_cases same : selectedIn path fs row active use = .ok u
    · have eq := selected_family same
      split <;> (try split) <;> simp_all
    · split <;> (try split) <;> simp_all

theorem refused_iff : resolve path fs row active = .error msg ↔ Refused path fs row active msg := by
  unfold Refused
  simp only [←Declared.invocation_iff]
  cases hit : invoke path row fs.families with
  | error _ => simp [resolve,hit,Except.mapError,bind,Except.bind]
  | ok use =>
    rw [infer_eq hit]
    cases asm : use.family.assembly <;> cases mode : active.assembly <;> simp [hit,asm,mode] <;> split <;> simp_all

theorem Call.resolved (h : Call path fs row active u) : Declared.Present fs.families u.name u.family ∧ u.family.statements := by
  obtain ⟨raw,hit,selected⟩ := h.1
  rw [Declared.resolved_inputs selected]
  simpa using hit.resolves

theorem Call.collections (h : Call path fs row active u) : u.books = fs.books := by
  obtain ⟨raw,_,selected⟩ := h.1
  rw [Declared.resolved_inputs selected]
  rfl

theorem Call.unique (h : Call path fs row active u) (k : Call path fs row active v) : u = v :=
  Except.ok.inj ((resolve_iff.mpr h).symm.trans (resolve_iff.mpr k))

end Fragment

end ViveProofs.Parser.Family
