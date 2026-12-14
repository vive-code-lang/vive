-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Lookup
import ViveProofs.Parser.Family.Collection.Origin

/-! A lookup uses literal comparisons or one of the indexed declaration
    families with the parameters and tables of its selected strategy. -/
namespace ViveProofs.Parser.Family
open Vive
open Vive.Surface.Frame.CodeLookup
open Vive.Core.Result (bind_ok)
open Grammar.Lexical (Name)
namespace Lookup
open Vive.Surface.Frame (DeclarationFamily)
open Vive.Surface.Frame.Substitution renaming Bindings → Env
open Diagnostics.Substitution (plan Segment)

def render (family : DeclarationFamily) (env : Env) (i : Nat) :=
  let site : Vive.Surface.Frame.RowOrigin :=
    {number := family.firstLine+i, file := some family.file, role := Vive.Surface.Frame.templateRole family.literal i}
  String.mk ((plan family.body[i]! (min family.indent (Vive.Surface.Frame.FamilyBody.padding family.body[i]!)) env "" site).flatMap Segment.output)

def renderAll (family : DeclarationFamily) (args : List String) :=
  let env := Std.HashMap.ofList (family.names.toList.zip args)
  (List.range family.body.size).map (render family env)

def Library (labels : Array Key) (family : DeclarationFamily) :=
  Collection.Origin "std/code_lookup.vive" source (strategy labels).family family

def rendered (family : DeclarationFamily) (op group : String) (labels : Array Key) :=
  match strategy labels with
  | .literals => (Literals.rows op labels).toList
  | .indexed =>
    let (packed,longest,mask) := tables group labels
    packed.toList ++ renderAll family [op,group,toString longest,toString mask]
  | .single t => (t.render group).toList ++ renderAll family (op::group::t.shape.parameters)

private theorem row_eq (family : DeclarationFamily) (env : Env) (i : Nat) :
    (family.row i env).text = render family env i := by
  unfold DeclarationFamily.row render
  rw [Diagnostics.Substitution.instantiate_eq]
  apply String.ext
  exact Diagnostics.Substitution.fold_text _ _

private theorem body_eq (family : DeclarationFamily) (args) :
    (Vive.Surface.Frame.CodeLookup.searchBody family args).toList = renderAll family args := by
  simp [Vive.Surface.Frame.CodeLookup.searchBody,renderAll,row_eq]

private theorem generate (read : (standard.templates source).get = .ok fs)
    (found : fs[(strategy labels).family]? = some family) :
    standard op group labels = .ok (rendered family op group labels).toArray := by
  unfold standard standard.render
  rw [read]
  simp only [bind,Except.bind,found]
  unfold rendered
  cases strategy labels <;> simp only [pure,Except.pure,Except.ok.injEq]
  all_goals apply Array.toList_inj.mp; simp [body_eq]

theorem standard_iff :
    standard op group labels = .ok lines ↔ ∃ d, Library labels d ∧ lines.toList = rendered d op group labels := by
  constructor
  · intro h
    obtain ⟨fs,read,result⟩ := bind_ok h
    cases found : fs[(strategy labels).family]? with
    | none => simp [found] at result
    | some d =>
      rw [generate read found] at h
      cases h
      exact ⟨d,(Collection.lookup_iff read).mp found,rfl⟩
  · rintro ⟨d,⟨_,_,_,doc,hit⟩,eq⟩
    rw [generate doc.run (doc.lookup.mpr hit),←eq]

end Lookup

end ViveProofs.Parser.Family
