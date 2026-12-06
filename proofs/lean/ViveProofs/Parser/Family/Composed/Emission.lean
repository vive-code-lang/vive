-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Composed.Directive
import ViveProofs.Parser.Family.Composed.Block
import ViveProofs.Parser.Family.Output.Source

/-! Each ordinary row of a composed template is first rendered
    at its authored location. If a named application is present,
    its operands come from that rendered row and its emitted text
    comes from the selected definition. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (StaticBlock FamilyBody DeclarationFamilies ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (Buffer)
open Vive.Surface.Frame.Substitution renaming Bindings → ScopeMap
namespace Composed
open Vive.Source (WordArithmetic)
open Vive.Surface.Frame.FamilyOutput (emit directive named)
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Core.Result (bind_ok)

def line (body : FamilyBody) (i : Nat) := body.first+i+1

def Copy (path : String) (body : FamilyBody) (env : ScopeMap) (i : Nat) (row : ExpandedRow) :=
  Assembly.Outcome path {number:=line body i} body.rows[i]! body.indent (Vive.Surface.Frame.Assembly.bindings body.literal body.indent i env) "" (.ok row)

def Invoked (path : String) (fs : DeclarationFamilies) (body : FamilyBody) (i : Nat) (r : ExpandedRow) (u : Use) :=
  Declared.Document (Declared.UseSpec fs false) path r.text (line body i) u

inductive Piece (path : String) (fs : DeclarationFamilies) (mask : Nat → Bool)
    (body : FamilyBody) (env : ScopeMap) (i : Nat) (mode : WordArithmetic) : List ExpandedRow → Prop
  | row (no : ¬Apply body mask i) (copy : Copy path body env i r) : Piece path fs mask body env i mode [r]
  | named (yes : Apply body mask i) (copy : Copy path body env i r) (app : Invoked path fs body i r u)
      (made : Output.Named u (line body i) mode rows) : Piece path fs mask body env i mode rows

theorem copy_iff {body : FamilyBody} : body.expandRow path i env = .ok r ↔ Copy path body env i r := Assembly.expandLine_iff

theorem Copy.origin (h : Copy path body env i r) : r.origin.file = none ∧ r.origin.number = line body i :=
  Assembly.origin (copy_iff.mpr h)

theorem emit_iff : emit path fs (directive body mask i) body env i s = .ok t ↔
    ∃ rows, Piece path fs mask body env i s.arithmetic rows ∧ Output.Flow s rows t := by
  unfold emit
  constructor
  · intro h
    obtain ⟨r,read,next_⟩ := bind_ok h
    dsimp only at next_
    split at next_
    next yes =>
      obtain ⟨u,app,emit_⟩ := bind_ok next_
      obtain ⟨rows,made,flow⟩ := Output.named_iff.mp emit_
      exact ⟨rows,.named (apply_iff.mp yes) (copy_iff.mp read) (Declared.application_iff.mp (located.mp app)) made,flow⟩
    next no =>
      cases next_
      exact ⟨[r],.row (mt apply_iff.mpr no) (copy_iff.mp read),Output.flow_iff.mp rfl⟩
  · rintro ⟨_,h,flow⟩
    cases h with
    | row no copy =>
      simp only [copy_iff.mpr copy,bind,Except.bind,if_neg (mt apply_iff.mp no)]
      exact congrArg Except.ok (Output.flow_iff.mpr flow)
    | named yes copy call made =>
      have app := Declared.application_iff.mpr call
      unfold line at app
      simp only [copy_iff.mpr copy,bind,Except.bind,if_pos (apply_iff.mpr yes),app,Except.mapError]
      exact Output.named_iff.mpr ⟨_,made,flow⟩

end Composed

end ViveProofs.Parser.Family
