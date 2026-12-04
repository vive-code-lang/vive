-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.CapturedFields

/-! From an ordinary procedure in a linked lexical file to the
    physical source declaration. The final signature is the
    initial signature with the file's nominal substitution. -/
namespace ViveProofs.CoreSyntax
open Vive.Source (Declaration Procedure Signature)
open Vive.Surface.Frame (TypeNames)

namespace File

def retyped (scope : TypeNames) (p : Procedure) :=
  if scope.isEmpty then p.frame else (scope.shadow p.name).signature p.frame

theorem indexed (types : TypeNames) (sig : d.procedure = some p) :
    (types.declaration d).procedure = some {p with frame := retyped types p} := by
  unfold TypeNames.declaration retyped
  simp only [Id.run,sig,span_eq,pure_bind]
  split
  · exact sig
  · rfl

private theorem body (types : TypeNames) (d : Declaration) : (types.coreBody d).procedure = d.procedure := by
  unfold TypeNames.coreBody
  dsimp only
  split
  · rfl
  · split <;> rfl

def RowMap (raw named : Declaration) :=
  Layouts.Matches Diagnostics.Captured.Row raw.body.toList named.body.toList

theorem NamedSite.retyped_rows (site : NamedSite types file rows d) (has : d.procedure = some q) :
    ∃ raw p, RowMap raw d ∧ d.header.number = raw.header.number ∧ Site file rows raw ∧ raw.procedure = some p ∧
      Header.Declared raw.header.words p ∧ d.header = (types.declaration raw).header ∧ q.frame = File.retyped types p := by
  obtain ⟨raw,where_,rfl,coord,_⟩ := site.original
  obtain ⟨_,_,_,_,_,_,int,_⟩ := show Site file rows raw from where_
  obtain ⟨p,opening,parsed⟩ := int.declared
  rw [body,indexed types opening] at has
  cases Option.some.inj has
  refine ⟨raw,p,?_,congrArg (·.2.1) coord,where_,opening,by rw [int.opening]; exact parsed,Names.header ..,rfl⟩
  have rows := Names.body_rows types (types.declaration raw)
  rw [Names.body types opening] at rows
  exact rows.imp (fun _ _ h => ⟨congrArg (·.2.1) h.coords,congrArg Prod.fst h.coords,h.words⟩)

theorem NamedSite.retyped (site : NamedSite types file rows d) (has : d.procedure = some q) :
    ∃ raw p, d.header.number = raw.header.number ∧ Site file rows raw ∧ raw.procedure = some p ∧
      Header.Declared raw.header.words p ∧ d.header = (types.declaration raw).header ∧ q.frame = File.retyped types p := by
  obtain ⟨raw,p,_,proof⟩ := site.retyped_rows has
  exact ⟨raw,p,proof⟩

end File

namespace Linked
open ViveProofs.Diagnostics.Captured (Textual)

structure CapturedHeader (text path : String) (number : Nat) (sig : Vive.Source.Signature) where
  rows : List Vive.Source.Rows.Row
  stop : Vive.Source.Rows.Cursor
  document : File.Document text rows stop
  raw : Declaration
  site : File.Site (some path) rows raw
  procedure : Procedure
  original : raw.procedure = some procedure
  position : number = raw.header.number
  parsed : Header.Declared raw.header.words procedure
  types : TypeNames
  scope : sig = File.retyped types procedure

theorem captured_rows (input : Textual files path text) (read : files.moduleAt path text = .ok unit)
    (mem : d ∈ unit.declarations.toList) (kind : Physical d.header.words) (opened : d.procedure = some q) :
    ∃ header : CapturedHeader text path d.header.number q.frame, File.RowMap header.raw d := by
  obtain ⟨m,parse,link⟩ := Diagnostics.Captured.moduleAt input.toReads read
  obtain ⟨d',member,corresponds⟩ := link.each d mem
  have shape := corresponds.form (by simp [opened]) kind
  obtain ⟨_,_,cache,parsed⟩ := parseAt_original input parse
  obtain ⟨rows,_,doc,site⟩ := File.procedure_named (Bool.and_eq_true_iff.mp input.format).2 cache parsed member shape.block
  have eq := corresponds.frame
  rw [opened] at eq
  cases first : d'.procedure
  · simp [first] at eq
  · simp [first] at eq
    obtain ⟨raw,p,lookup,loc,decl,original,head,_,names_⟩ := site.retyped_rows first
    refine ⟨⟨rows,_,doc,raw,decl,p,original,corresponds.header.trans loc,head,_,eq.trans names_⟩,?_⟩
    exact Layouts.Matches.trans lookup corresponds.lines (fun _ _ _ => Diagnostics.Captured.Row.trans)

theorem captured_header (input : Textual files path text) (read : files.moduleAt path text = .ok unit)
    (mem : d ∈ unit.declarations.toList) (kind : Physical d.header.words) (opened : d.procedure = some q) :
    Nonempty (CapturedHeader text path d.header.number q.frame) := by
  obtain ⟨h,_⟩ := captured_rows input read mem kind opened
  exact ⟨h⟩

end Linked
end ViveProofs.CoreSyntax
