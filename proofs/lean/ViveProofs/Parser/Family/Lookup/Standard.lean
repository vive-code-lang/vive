-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Lookup
import ViveProofs.Parser.Family.Collection.Origin

/-! A lookup uses literal comparisons or the standard declaration
    family with four actuals and generated tables. -/
namespace ViveProofs.Parser.Family
open Vive
open Vive.Surface.Frame.CodeLookup
open Vive.Core.Result (bind_ok)
open Grammar.Lexical (Name)
namespace Lookup
open Vive.Surface.Frame (DeclarationFamily declarationFamilies)
open Vive.Surface.Frame.Substitution renaming Bindings → Env
open Diagnostics.Substitution (plan Segment)

def actuals (op group : String) (longest mask : Nat) := #[op,group,toString longest,toString mask]

def render (family : DeclarationFamily) (env : Env) (i : Nat) :=
  String.mk ((plan family.body[i]! family.indent env "").flatMap Segment.output)

def renderAll (family : DeclarationFamily) (op group : String) (longest mask : Nat) :=
  let env := Std.HashMap.ofList (family.parameters.toList.zip (actuals op group longest mask).toList)
  (List.range family.body.size).map (render family env)

def Library (family : DeclarationFamily) := Collection.Origin "std/code_lookup.vive" source "CodeLookup" family

def rendered (family : DeclarationFamily) (op group : String) (labels : Array Key) :=
  if Literals.prefer labels then (Literals.rows op labels).toList
  else
    let (packed,longest,mask) := tables group labels
    packed.toList ++ renderAll family op group longest mask

private theorem row_eq (family : DeclarationFamily) (env : Env) (i : Nat) :
    (family.row i env).text = render family env i := by
  unfold DeclarationFamily.row render
  rw [Diagnostics.Substitution.instantiate_eq]
  apply String.ext
  exact Diagnostics.Substitution.fold_text _ _

private theorem generate (read : declarationFamilies "std/code_lookup.vive" source = .ok fs)
    (found : fs["CodeLookup"]? = some family) :
    standard op group labels = .ok (rendered family op group labels).toArray := by
  unfold standard
  rw [read]
  unfold rendered
  by_cases direct : Literals.prefer labels
  · simp [bind,Except.bind,pure,Except.pure,found,direct]
  · simp only [bind,Except.bind,found,direct,Bool.false_eq_true,↓reduceIte,pure,Except.pure,Except.ok.injEq,row_eq]
    unfold renderAll actuals
    apply Array.toList_inj.mp
    simp

theorem standard_iff :
    standard op group labels = .ok lines ↔ ∃ d, Library d ∧ lines.toList = rendered d op group labels := by
  constructor
  · intro h
    obtain ⟨fs,read,_⟩ := bind_ok h
    cases found : fs["CodeLookup"]? with
    | none => simp [standard,read,found,bind,Except.bind] at h
    | some d =>
      rw [generate read found] at h
      cases h
      exact ⟨d,(Collection.lookup_iff read).mp found,rfl⟩
  · rintro ⟨d,⟨_,_,_,doc,hit⟩,eq⟩
    rw [generate doc.run (doc.lookup.mpr hit),←eq]

end Lookup

end ViveProofs.Parser.Family
