-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Composed.Named

/-! Each ordinary row of a composed template is first rendered
    at its authored location. If a named application is present,
    its operands come from that rendered row and its emitted text
    comes from the selected definition. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (Codes StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer)
open Vive.Surface.Frame.Substitution renaming Bindings → ScopeMap
namespace Composed
open Vive.Source (ArithmeticMode)
open Vive.Surface.Frame.FamilyOutput (emit directive named namedSelection needsCollections instances)
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Core.Result (bind_ok)

def Applied (codes : Codes) (u : Use) (n : Nat) (prior : ArithmeticMode) (rows : List ExpandedRow) :=
  (Loops u ∧ Expanded codes u n prior rows) ∨ (¬Loops u ∧ Output.Named u n prior rows)

theorem applied_iff :
    (if needsCollections u then namedSelection codes u n s else named u n s) = .ok t ↔
      ∃ rows, Applied codes u n s.arithmetic rows ∧ Output.Flow s rows t := by
  by_cases loops : Loops u <;> simp [loops_iff,Applied,loops,expanded_iff,Output.named_iff]

def Invoked (path : String) (fs : DeclarationFamilies) (body : FamilyBody) (i : Nat) (r : ExpandedRow) (u : Use) :=
  Declared.Document (Declared.Application (Declared.origin r) fs false) path r.text (line body i) u

inductive Piece (codes : Codes) (path : String) (fs : DeclarationFamilies) (mask : Nat → Bool)
    (body : FamilyBody) (env : ScopeMap) (i : Nat) (mode : ArithmeticMode) : List ExpandedRow → Prop
  | row (no : ¬Apply body mask i) (copy : Copy path body env i r) : Piece codes path fs mask body env i mode [r]
  | named (yes : Apply body mask i) (copy : Copy path body env i r) (app : Invoked path fs body i r u)
      (made : Applied codes u (line body i) mode rows) : Piece codes path fs mask body env i mode rows

theorem emit_iff : emit codes path fs (directive body mask i) body env i s = .ok t ↔
    ∃ rows, Piece codes path fs mask body env i s.arithmetic rows ∧ Output.Flow s rows t := by
  unfold emit
  constructor
  · intro h
    obtain ⟨r,read,next_⟩ := bind_ok h
    dsimp only at next_
    split at next_
    next yes =>
      obtain ⟨u,app,emit_⟩ := bind_ok next_
      obtain ⟨rows,made,flow⟩ := applied_iff.mp emit_
      exact ⟨rows,.named (apply_iff.mp yes) (copy_iff.mp read) (by simpa [Invoked,(copy_iff.mp read).origin.2] using Declared.invocation_iff.mp (located.mp app)) made,flow⟩
    next no =>
      cases next_
      exact ⟨[r],.row (mt apply_iff.mpr no) (copy_iff.mp read),Output.flow_iff.mp rfl⟩
  · rintro ⟨_,h,flow⟩
    cases h with
    | row no copy =>
      simp only [copy_iff.mpr copy,bind,Except.bind,if_neg (mt apply_iff.mp no)]
      exact congrArg Except.ok (Output.flow_iff.mpr flow)
    | named yes copy call made =>
      unfold Invoked at call
      rw [←copy.origin.2] at call
      have app := Declared.invocation_iff.mpr call
      simp only [copy_iff.mpr copy,bind,Except.bind,if_pos (apply_iff.mpr yes),app,Except.mapError]
      exact applied_iff.mpr ⟨_,made,flow⟩

def declarations (codes : Codes) (path : String) (fs : DeclarationFamilies) (mask : Nat → Bool) : Rules where
  writer := {codes,path,mask,put:=emit codes path fs}
  accepts := fun _ => True
  piece := Piece codes path fs mask
  check := by simp [pure,Except.pure]
  emit := emit_iff

def Plan (codes : Codes) (path : String) (fs : DeclarationFamilies) (mask : Nat → Bool)
    (b : StaticBlock) (prior : ArithmeticMode) (rows : List ExpandedRow) :=
  Trace (declarations codes path fs mask) (all b {}) prior rows

theorem instances_iff : instances codes path fs mask b env s = .ok t ↔
    ∃ rows, Trace (declarations codes path fs mask) (all b env) s.arithmetic rows ∧ Output.Flow s rows t := by
  change Vive.Surface.Frame.FamilyOutput.selections (declarations codes path fs mask).writer _ _ _ = _ ↔ _
  rw [all_eq,perform_iff]

def Built (codes : Codes) (path : String) (fs : DeclarationFamilies) (mask : Nat → Bool) (b : StaticBlock)
    (mode : Vive.Source.ArithmeticMode) (out : Buffer) :=
  Plan codes path fs mask b mode out.rows.toList ∧ Output.current mode out.rows.toList out.arithmetic

theorem built_iff : instances codes path fs mask b {} {arithmetic:=mode} = .ok buf ↔ Built codes path fs mask b mode buf := by
  rw [instances_iff]
  constructor
  · rintro ⟨rows,h,eq,effect⟩
    change buf.rows.toList = rows at eq
    subst rows
    exact ⟨h,effect⟩
  · rintro ⟨h,mode⟩; exact ⟨_,h,rfl,mode⟩

end Composed

end ViveProofs.Parser.Family
