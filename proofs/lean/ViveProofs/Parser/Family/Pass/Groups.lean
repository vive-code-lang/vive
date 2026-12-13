-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Pass.Step
import ViveProofs.Text.Prefix
import Vive.Source.Headers

/-! Every selected declaration block has lexical boundaries. Reading
    the closing boundary restores the caller's settings. -/
namespace ViveProofs.Parser.Family.Pass
open Vive.Source
open Vive.Surface.Lexer (ascii byteAt)
open Vive.Surface.Frame (ExpandedRow GroupBoundary)
open Vive.Surface.Frame.FamilyOutput (enter beginFamily dedent)

inductive Groups : List ExpandedRow → Prop
  | empty : Groups []
  | one (header : Bodies.isNamespace row.text.toSubstring) :
      Groups (([row] ++ body) ++ [dedent row.origin.number])
  | append (first : Groups xs) (rest : Groups ys) : Groups (xs ++ ys)

private theorem same (text : String) : (text.toSubstring == text.toSubstring) := by
  have suffix : Text.Suffix text 0 (text.toList ++ []) := by simpa using Text.Suffix.start text
  have exact_ := (suffix.eq_window text).mpr rfl
  rw [Nat.zero_add] at exact_
  exact exact_

private theorem blockHeader : Bodies.isNamespace "namespace".toSubstring := by
  simp [Bodies.isNamespace,show RowHead.firstByte "namespace".toSubstring = ascii 'n' by decide +kernel,same]

private theorem flat (h : Output.Copies file b values rows) : Groups rows := by
  induction h with
  | empty => exact .empty
  | next first _ ih =>
    obtain ⟨_,_,rfl⟩ := first
    exact .append (.one blockHeader) ih

private theorem composed (body : Body lines start b.body)
    (h : Composed.Trace rules (.copies b env values) rows) : Groups rows := by
  induction values generalizing rows with
  | nil => cases h; exact .empty
  | cons _ _ ih =>
    cases h with
    | copy item rest =>
      refine .append ?_ (ih rest)
      cases item with
      | marked => exact .one blockHeader
      | unmarked no =>
        have bounds := body.bounds
        have size := body.size
        have full : b.body.rows.isEmpty = false := by simp [Array.isEmpty, size]; omega
        simp [Vive.Surface.Frame.FamilyOutput.Writer.groupSite?,full] at no

theorem Step.groups (h : Step path lines mask fs s e t)
    (selected : match e.cause with
      | .instance_ _ | .repeated _ | .selection _ | .instances _ | .iteration => True
      | _ => False) : Groups e.rows := by
  cases h with
  | instance_ _ _ _ made _ | repeated _ _ _ _ made _ =>
    obtain ⟨_,_,rfl⟩ := made
    exact .one blockHeader
  | selection _ _ _ made _ => exact flat made
  | instances _ block _ _ made =>
    obtain ⟨_,_,_,body⟩ := block
    exact composed body made
  | iteration _ _ _ body made =>
    dsimp only
    rw [enclose_rows]
    split
    · exact .one (by assumption)
    · exact composed body made
  | _ => contradiction

theorem opened (ctx : Headers.Context) (s : Headers.Scope) (r : Rows.Row)
    (header : Bodies.isNamespace r.slice) (ok : ctx.ordinary s r = .ok next_) :
    next_.parents = s.toSettings :: s.parents ∧
    next_.arithmetic = (GroupBoundary.at ctx.sites r.number).mode s.arithmetic ∧
    ctx.toHeaderBindings.enter (GroupBoundary.at ctx.sites r.number) s.defaults = .ok next_.defaults := by
  have n : RowHead.firstByte r.slice = ascii 'n' := beq_iff_eq.mp (Bool.and_eq_true_iff.mp header).1
  have local_ : ¬ RowHead.begins r.slice ["import","proc"] := by
    simp [RowHead.begins,RowHead.after?,RowHead.dropPrefix?,n,
      show "import".isEmpty = false by decide,show (ascii 'n' == byteAt "import" 0) = false by decide +kernel]
  unfold Headers.Context.ordinary at ok
  dsimp only at ok
  rw [if_neg local_,if_pos header] at ok
  simp only [pure_bind] at ok
  obtain ⟨_,_,done⟩ := Vive.Core.Result.bind_ok ok
  obtain ⟨_,roles,done⟩ := Vive.Core.Result.bind_ok done
  cases done
  exact ⟨rfl,rfl,roles⟩

/-- The caller's defaults and edit permissions cannot affect a copy.
    Separately named input groups remain available for explicit splices. -/
theorem family_roles (b : HeaderBindings) (d e : Vive.Surface.Frame.PlaceTypes) (sameGroups : d.groups = e.groups) :
    b.enter (.family mode path roles) d = b.enter (.family mode path roles) e := by
  simp only [HeaderBindings.enter,sameGroups]

/-- At the matching dedent all lexical settings return, including
    arithmetic and role permissions. Declared input groups stay available. -/
theorem restored (ctx : Headers.Context) (before pending : Headers.Scope) (r : Rows.Row)
    (close : r.slice = Bodies.namespaceEnd.toSubstring)
    (matching : pending.parents = before.toSettings :: before.parents)
    (ok : ctx.ordinary pending r = .ok after_) :
    after_.parents = before.parents ∧
    after_.toSettings = {before.toSettings with defaults.groups := pending.defaults.groups} := by
  unfold Headers.Context.ordinary at ok
  dsimp only at ok
  have end_ : Bodies.isNamespaceEnd Bodies.namespaceEnd.toSubstring := same _
  rw [close,if_neg (by decide),if_neg (by decide),if_pos end_] at ok
  simp only [pure_bind] at ok
  by_cases valid : (GroupBoundary.at ctx.sites r.number).closes
  · rw [if_pos valid,matching] at ok
    cases ok
    exact ⟨rfl,rfl⟩
  · rw [if_neg valid] at ok
    cases ok

open Vive.Surface (Site)
open Vive.Surface.Frame (RowOrigin)

theorem earlier_signature (s : InputTemplates) (origin : String × Nat) (name : String) :
    s.before origin name = some site ↔
      s.imports.definitions[origin.1]?.bind (·[Vive.Surface.Frame.Logical.publicKey name]?) = some site ∧
      (site.file = origin.1 → site.firstLine < origin.2) := by
  simp [InputTemplates.before,Option.bind_eq_some,guard,failure,← and_assoc,exists_and_right]

theorem signature_origin (sites : Array RowOrigin) (family? : Option (String × Nat)) (name : Site) (candidate : Option Site) :
    signatureOrigin? sites family? name candidate = some origin ↔
    ∃ owner, sites[name.sourceLine-1]?.bind (·.owner? name.sourceColumn) = some owner ∧
      (owner.inputs?.map (·.definition) = some origin ∨
       owner.inputs? = none ∧ family? = some origin ∧ owner.file = origin.1 ∧
       ¬ ∃ sibling, candidate.bind (fun s => sites[s.sourceLine-1]?) = some sibling ∧
         sibling.file = some owner.file ∧ sibling.instance? = owner.instance?) := by
  cases known : sites[name.sourceLine-1]?.bind (·.owner? name.sourceColumn) with
  | none => simp [signatureOrigin?,known]
  | some owner =>
    cases inputs : owner.inputs? with
    | some st => simp [signatureOrigin?,known,inputs]
    | none =>
      rcases origin with ⟨file,line⟩
      cases found : candidate.bind (fun s => sites[s.sourceLine-1]?) <;>
        simp [signatureOrigin?,known,inputs,found,Option.bind_eq_some,guard,failure,← and_assoc]

end ViveProofs.Parser.Family.Pass
