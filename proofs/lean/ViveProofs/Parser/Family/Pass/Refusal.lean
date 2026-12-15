-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Pass.Document

/-! A failed first pass has a valid prefix and a first failing
    request. The preceding events are fully accounted for and
    the diagnostic belongs to that request. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow TemplateScope StaticBlock)
open Vive.Surface.Frame.FamilyPass
open Vive.Surface.Frame.DeclarationFamily (Use)
open Vive.Core.Result (bind_ok)

namespace Pass
open Vive.Surface.Frame.CodeLookup (expand)
open Vive.Surface.Frame.DeclarationFamily (application)
open Vive.Surface.Frame.FamilyOutput (named namedSelection selected instances)

theorem bind_failed {read : Except ε α} {f : α → Except ε β} :
    (read >>= f) = .error msg ↔ read = .error msg ∨ ∃ x, read = .ok x ∧ f x = .error msg := by
  cases read <;> simp [bind,Except.bind]

/-- A block can fail during preparation, indexing or deferred selection. -/
theorem iteration_failed :
    Vive.Surface.Frame.FamilyPass.iteration path lines mask s = .error msg ↔
      selection path lines mask s.pos = .error msg ∨
        ∃ read, selection path lines mask s.pos = .ok (.scoped read) ∧
          (s.books.advance path s.output = .error msg ∨
            ∃ books, s.books.advance path s.output = .ok books ∧ read books.codes = .error msg) := by
  unfold Vive.Surface.Frame.FamilyPass.iteration
  cases selection path lines mask s.pos with
  | error => simp [bind,Except.bind]
  | ok pick => cases pick <;> simp [bind_failed,pure,Except.pure]

private theorem branch_failed {q : Bool} {a b : Except ε α} :
    (if q then a else b) = .error msg ↔ (q ∧ a = .error msg) ∨ (¬q ∧ b = .error msg) := by
  cases q <;> simp

def Problem (path : String) (lines : Array String) (mask : Nat → Prop) (fs : TemplateScope)
    (s : State) (msg : String) : Prop :=
  let n := s.pos+1
  let head := Vive.Surface.Frame.FamilyBody.group lines s.pos
  match route mask lines s.pos with
  | .lookup => expand path lines s.pos = .error msg
  | .project => Vive.Surface.Frame.CodeProjection.expand path lines s.pos s.output s.books fs = .error msg
  | .selection => Vive.Surface.Frame.FamilyPass.iteration path lines (masked mask) s = .error msg ∨
      ∃ b scope, Iteration path lines (masked mask) s b scope ∧
        match scope with
        | none => selected path b s.output = .error msg
        | some books => instances books.codes path fs (masked mask) b {} #[] = .error msg
  | .instance_ => application path head.2 n fs = .error msg ∨
      ∃ u, Declared.Document (Declared.UseSpec fs false) path head.2 n u ∧
        ((Composed.Loops u ∧ (s.books.advance path s.output = .error msg ∨
          ∃ books, s.books.advance path s.output = .ok books ∧ namedSelection books.codes path fs u {line := n} s.output = .error msg)) ∨
        (¬ Composed.Loops u ∧ named u {line := n} s.output = .error msg))
  | .literal =>
      match Vive.Surface.Frame.FamilyAssembly.leafEnd? lines s.pos with
      | none => False
      | some stop => s.books.advance path s.output = .error msg ∨
          ∃ books, s.books.advance path s.output = .ok books ∧
            Staged.Rejection (Vive.Surface.Frame.FamilyAssembly.leafUse path lines s.pos stop books.codes) "" msg
  | _ => False

theorem problem_iff (ok : Collection.Mask hidden mask) (live : s.pos < lines.size) :
    visit path lines hidden fs s = .error msg ↔ Problem path lines mask fs s msg := by
  simp only [Problem,visit,route_eq ok,copies_eq]
  cases route mask lines s.pos <;>
    simp [masked_eq ok,bind_failed,Declared.application_iff,Prod.exists,Option.exists,iteration_iff live,
      pure,Except.pure,branch_failed,Composed.loops_iff]
  cases Vive.Surface.Frame.FamilyAssembly.leafEnd? lines s.pos <;>
    simp [bind_failed,Staged.rejected_iff,pure,Except.pure]

def Failed (path : String) (lines : Array String) (mask : Nat → Prop) (fs : TemplateScope)
    (s : State) (msg : String) :=
  ∃ es t, Walk path lines mask fs s es t ∧ t.pos < lines.size ∧ Problem path lines mask fs t msg

private theorem failure (ok : Collection.Mask hidden mask) (h : run path lines hidden fs s = .error msg) :
    Failed path lines mask fs s msg := by
  rw [run] at h
  split at h
  next live =>
    rcases bind_failed.mp h with stop|⟨t,pass,next⟩
    · exact ⟨[],s,.here,live,(problem_iff ok live).mp stop⟩
    · obtain ⟨e,step⟩ := (visit_iff ok live).mp pass
      have inc := step.forward live
      obtain ⟨es,u,walk,rest⟩ := failure ok next
      exact ⟨e::es,u,.next live step walk,rest⟩
  next => contradiction
termination_by lines.size-s.pos

theorem failed_iff (ok : Collection.Mask hidden mask) :
    run path lines hidden fs s = .error msg ↔ Failed path lines mask fs s msg := by
  constructor
  · exact failure ok
  · rintro ⟨_,_,walk,live,bad⟩
    rw [walk.resume ok,run,if_pos live,(problem_iff ok live).mpr bad]
    rfl

open Vive.Source.Comments (templateRows templateMask)
open CoreSyntax.Comments (Input Protected rows_iff template_mask)

def Refusal (path text : String) (deps : TemplateScope) (msg : String)
    (codes : Vive.Surface.Frame.Codes := {}) :=
  Scope.prepare path text deps = .error msg ∨
    ∃ fs lines, Scope.Layers path text deps fs ∧ Input text lines ∧ Failed path lines (Protected text) fs {books := {groups := codes}} msg

theorem refused_iff : prepare path text deps codes = .error msg ↔ Refusal path text deps msg codes := by
  have mask : Collection.Mask (templateMask (templateRows text)) (Protected text) := fun _ => template_mask
  change (Scope.prepare path text deps >>= fun fs => run path (templateRows text) (templateMask (templateRows text)) fs {books := {groups := codes}} >>= _) =
    .error msg ↔ _
  simp [bind_failed,Refusal,Scope.layers_iff,failed_iff mask,←rows_iff,pure,Except.pure]

theorem outcomes (path text : String) (deps : TemplateScope)
    (codes : Vive.Surface.Frame.Codes := {}) :
    (∃ p, Record path text deps p codes) ∨ (∃ msg, Refusal path text deps msg codes) := by
  cases h : prepare path text deps codes with
  | ok p => exact .inl ⟨p,prepare_iff.mp h⟩
  | error msg => exact .inr ⟨msg,refused_iff.mp h⟩

end Pass

end ViveProofs.Parser.Family
