-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Pass
import ViveProofs.CoreSyntax.Headers.Prefix.Phrase
import ViveProofs.Parser.Family.Directive.Copied
import ViveProofs.Parser.Family.Collection.Visit

/-! Dispatch at each physical row in source order. A row
    beginning inside a comment takes priority over every
    directive. Lookup requires a separate word after the name. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies StaticBlock)
open Vive.Surface.Frame.FamilyPass
open Vive.Surface.Frame.DeclarationFamily (Use)
open Vive.Core.Result (bind_ok)

namespace Pass
open CoreSyntax.Headers
open Vive.Surface.Frame (hasCodeLookup)
def LookupRow (line : String) :=
  (Prefix.Phrase line.toList ["codes"] ∨ Prefix.Phrase line.toList ["pub","codes"]) ∧
    "lookup" ∈ (Vive.Source.codeParts (Vive.Source.catalogWords line.toSubstring)).1.drop 2

theorem lookup_row {line : String} : hasCodeLookup line.toSubstring ↔ LookupRow line := by
  simp only [hasCodeLookup,LookupRow,Vive.Source.codesHead,Prefix.codes,Bool.and_eq_true,Bool.or_eq_true,Prefix.copied,List.contains_iff_mem]

noncomputable def route (mask : Nat → Prop) (lines : Array String) (i : Nat) : Kind := by
  classical
  let line := lines[i]!
  exact if mask (i+1) then .hidden
    else if LookupRow line then .lookup
    else if Vive.Source.projectedCollection line.toSubstring then .project
    else if Directive.Defines line then .definition
    else if Directive.Applies line.toList [] then .instance_
    else if Vive.Source.Bodies.isNamespace line.toSubstring then .iteration
    else if Directive.Selection line.toList [] then if StaticBlock.needsScope (Vive.Surface.Frame.FamilyBody.group lines i).2 then .iteration else .selection
    else .literal

theorem route_eq {lines : Array String} (ok : Collection.Mask hidden mask) :
    classify (hidden.contains (i+1)) lines i = route mask lines i := by
  classical
  simp only [route,classify,ok (i+1),lookup_row,Directive.defines_row,Directive.applies_row,Directive.selection_row]

theorem hidden_iff : route mask lines i = .hidden ↔ mask (i+1) := by
  unfold route
  dsimp only
  split
  · simp_all
  · repeat' first | split | simp_all

theorem lookup_iff : route mask lines i = .lookup ↔ ¬mask (i+1) ∧ LookupRow lines[i]! := by
  unfold route
  dsimp only
  repeat' first | split | simp_all

end Pass

end ViveProofs.Parser.Family
