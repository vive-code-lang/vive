-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Composed.Named

/-! Each ordinary row of a composed template is first rendered
    at its authored location. If a named application is present,
    the same bindings render every continued row. Together they select
    the definition that supplies the emitted text. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (Codes StaticBlock FamilyBody TemplateScope ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer)
open Vive.Surface.Frame.FamilyOutput (InstanceScope)
namespace Composed
open Vive.Surface.Frame.FamilyOutput (emit directive named namedSelection needsCollections instances)
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Core.Result (bind_ok)

def Applied (codes : Codes) (path : String) (fs : TemplateScope) (u : Use) (n : Nat) (rows : List ExpandedRow) :=
  (Loops u ∧ Expanded codes path fs u n rows) ∨ (¬Loops u ∧ Output.Named u n rows)

theorem applied_iff :
    (if needsCollections u then namedSelection codes path fs u n s else named u n s) = .ok t ↔
      ∃ rows, Applied codes path fs u n rows ∧ Output.Flow s rows t := by
  by_cases loops : Loops u <;> simp [loops_iff,Applied,loops,expanded_iff,Output.named_iff]

open Vive.Surface.Frame.FamilyFragment.Invocation (joined following)

def CallRow (path : String) (body : FamilyBody) (env : InstanceScope) (i : Nat) (head row : ExpandedRow) :=
  ∃ args, Output.Each (Copy path body env) (i+1) (FamilyBody.groupEnd body.rows i - (i+1)) args ∧
    joined head (following args (Vive.Source.Rows.nesting head.text.toSubstring 0)) = row

theorem callRow_iff : Vive.Surface.Frame.FamilyOutput.callRow body path env i head = .ok r ↔
    CallRow path body env i head r := by
  have rd : Output.Reader (fun j => body.expandRow path j env.values) (Copy path body env) := fun _ _ => copy_iff
  unfold Vive.Surface.Frame.FamilyOutput.callRow CallRow
  constructor
  · intro h
    obtain ⟨args,read,done⟩ := bind_ok h
    obtain ⟨_,each,flow⟩ := (Output.copy_iff rd).mp read
    exact ⟨_,each,by simpa [show args.toList = _ from flow] using Except.ok.inj done⟩
  · rintro ⟨args,read,rfl⟩
    have flow : Output.Flow #[] args args.toArray := by simp [Output.Flow]
    dsimp only
    rw [(Output.copy_iff rd).mpr ⟨_,read,flow⟩]
    simp [bind,Except.bind,pure,Except.pure]

theorem CallRow.origin (h : CallRow path body env i head r) : r.origin.number = head.origin.number := by
  obtain ⟨_,_,rfl⟩ := h
  unfold joined
  split <;> rfl

def Invoked (path : String) (fs : TemplateScope) (body : FamilyBody) (i : Nat) (r : ExpandedRow) (u : Use) :=
  Declared.Document (Declared.Application (Declared.origin r) fs false) path r.text (line body i) u

inductive Piece (codes : Codes) (path : String) (fs : TemplateScope) (mask : Nat → Bool)
    (body : FamilyBody) (env : InstanceScope) (i : Nat) : List ExpandedRow → Prop
  | row (no : ¬Apply body mask i) (copy : Copy path body env i r) : Piece codes path fs mask body env i [r]
  | named (yes : Apply body mask i) (copy : Copy path body env i head) (args : CallRow path body env i head r)
      (app : Invoked path fs body i r u)
      (made : Applied codes path fs u (line body i) rows) : Piece codes path fs mask body env i rows

theorem emit_iff : emit codes path fs (directive body mask i) body env i s = .ok t ↔
    ∃ rows, Piece codes path fs mask body env i rows ∧ Output.Flow s rows t := by
  unfold emit
  constructor
  · intro h
    obtain ⟨r,read,next_⟩ := bind_ok h
    dsimp only at next_
    split at next_
    next yes =>
      obtain ⟨row,args,next_⟩ := bind_ok next_
      obtain ⟨u,app,emit_⟩ := bind_ok next_
      obtain ⟨rows,made,flow⟩ := applied_iff.mp emit_
      exact ⟨rows,.named (apply_iff.mp yes) (copy_iff.mp read) (callRow_iff.mp args) (by
        simpa [Invoked,(callRow_iff.mp args).origin,(copy_iff.mp read).origin.2] using Declared.invocation_iff.mp (located.mp app)) made,flow⟩
    next no =>
      cases next_
      exact ⟨[r],.row (mt apply_iff.mpr no) (copy_iff.mp read),Output.flow_iff.mp rfl⟩
  · rintro ⟨_,h,flow⟩
    cases h with
    | row no copy =>
      simp only [copy_iff.mpr copy,bind,Except.bind,if_neg (mt apply_iff.mp no)]
      exact congrArg Except.ok (Output.flow_iff.mpr flow)
    | named yes copy args call made =>
      unfold Invoked at call
      rw [←copy.origin.2,←args.origin] at call
      have app := Declared.invocation_iff.mpr call
      simp only [copy_iff.mpr copy,bind,Except.bind,if_pos (apply_iff.mpr yes),callRow_iff.mpr args,app,Except.mapError]
      exact applied_iff.mpr ⟨_,made,flow⟩

def declarations (codes : Codes) (path : String) (fs : TemplateScope) (mask : Nat → Bool) : Rules where
  writer := {root:=path,templates:=fs,codes,path,mask,put:=emit codes path fs}
  accepts := fun _ => True
  piece := Piece codes path fs mask
  check := by simp [pure,Except.pure]
  emit := emit_iff

def Plan (codes : Codes) (path : String) (fs : TemplateScope) (mask : Nat → Bool)
    (b : StaticBlock) (rows : List ExpandedRow) :=
  Trace (declarations codes path fs mask) (all b {}) rows

theorem instances_iff : instances codes path fs mask b env s = .ok t ↔
    ∃ rows, Trace (declarations codes path fs mask) (all b env) rows ∧ Output.Flow s rows t := by
  change Vive.Surface.Frame.FamilyOutput.selections (declarations codes path fs mask).writer _ _ _ = _ ↔ _
  rw [all_eq,perform_iff]

theorem built_iff : instances codes path fs mask b {} #[] = .ok buf ↔
    Plan codes path fs mask b buf.toList := by
  rw [instances_iff]
  constructor
  · rintro ⟨rows,h,eq⟩
    change buf.toList = rows at eq
    exact eq.symm ▸ h
  · exact fun h => ⟨_,h,rfl⟩

end Composed

end ViveProofs.Parser.Family
