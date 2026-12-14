-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Output.Source
import ViveProofs.Parser.Family.Projection.Origin

/-! An emitted row originates at a positive line of a named
    input file. A rendered row carries its segment map in Unicode
    scalar coordinates. Synthesized group boundaries and lookup rows
    point to the declaration that requested them. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files Texts)
open Vive.Surface.Frame (RowOrigin ExpandedRow DeclarationFamily TemplateScope FamilyBody)
namespace Authorship
open CoreSyntax.Comments (Input)
open Vive.Surface.Frame.FamilyOutput (beginFamily)
open Diagnostics.Substitution (Segment sourceOffset)
open Collection (Origin)

def Field (src : String) (n : Nat) (text : String) := 0 < n ∧ (src.splitOn "\n")[n-1]? = some text

def Site (src : String) (n : Nat) := ∃ raw, Field src n raw

def Mapped (raw : String) (r : ExpandedRow) :=
  ∃ row ps, raw.length = row.length ∧ Assembly.Mapping row {r.origin with changes:=[]} r ps

inductive Control : ExpandedRow → Prop where
  | family : Control (beginFamily n f)
  | enter : Control (Vive.Surface.Frame.FamilyOutput.enter n)
  | dedent : Control (Vive.Surface.Frame.FamilyOutput.dedent n)

def Captured (src : String) (body : FamilyBody) :=
  ∀ j, (live : j < body.rows.size) → ∃ raw, Field src (body.first+j+1) raw ∧ raw.length = body.rows[j].length

def Projected (src : String) (r : ExpandedRow) :=
  ∃ w : Vive.Surface.Frame.FamilyOutput.Writer, ∃ body env i out, Captured src body ∧ i < body.rows.size ∧
    Vive.Surface.Frame.FamilyOutput.catalogDirective (Vive.Surface.Frame.FamilyOutput.directive body w.mask i) ∧
    w.catalog body env i (Vive.Surface.Frame.FamilyOutput.catalogEnd body i) = .ok out ∧ r ∈ out.toList

def Generated (path src : String) (r : ExpandedRow) :=
  Control r ∨
    (∃ lines rows, Input src lines ∧
    Lookup.Expansion (Lookup.block path lines (r.origin.number-1)) rows ∧ r.text ∈ rows ∧ r.origin.file = none ∧ r.origin.changes = []) ∨
    (r.origin.changes = [] ∧ ((∃ lines start prev fs books index stop ys, Input src lines ∧
      Projection.Expansion path lines start prev fs books index stop ys ∧ r ∈ ys) ∨ Projected src r))

def Original (texts : Texts) (file : String) (r : ExpandedRow) :=
  ∃ src raw, (r.origin.file.getD file,src) ∈ texts ∧ Field src r.origin.number raw ∧ (Mapped raw r ∨ Generated file src r)

def All (texts : Texts) (file : String) (rows : List ExpandedRow) := ∀ r ∈ rows, Original texts file r

def Scope (texts : Texts) (fs : TemplateScope) :=
  ∀ (key : String) (d : DeclarationFamily), Declared.Present fs key d →
    ∃ src, (d.file,src) ∈ texts ∧ ∃ original, Origin d.file src original d

theorem All.append (a : All src file xs) (b : All src file ys) : All src file (xs++ys) := List.forall_mem_append.mpr ⟨a,b⟩

theorem authored (h : Input src lines) (at_ : i < lines.size) :
    ∃ raw, Field src (i+1) raw ∧ raw.length = lines[i].length := by
  have eq := congrArg (fun xs : List Nat => xs[i]?) h.widths.symm
  simp [at_] at eq
  obtain ⟨s,hit,len⟩ := eq
  exact ⟨s,⟨Nat.zero_lt_succ _,hit⟩,len⟩

theorem located (site : Output.Located src template_ o r) (positive : 0 < o.number) (clear : o.changes = [])
    (member : (o.file.getD path,src) ∈ files) : Original files path r := by
  obtain ⟨raw,ps,hit,len,number,file_,map⟩ := site
  refine ⟨src,raw,by rwa [file_],by rw [number]; exact ⟨positive,hit⟩,.inl ⟨template_,ps,len,?_⟩⟩
  refine ⟨rfl,map.source,map.output,?_⟩
  intro i
  simpa [Vive.Surface.Frame.RowOrigin.column,clear] using map.column i

theorem layers (h : Parser.Family.Scope.Layers file src deps fs) (home : (file,src) ∈ texts)
    (imports : Scope texts deps) : Scope texts fs := by
  intro k d hit
  rcases hit with direct_ | inherited
  · rcases h.lookup.mp direct_ with own | ⟨_,other⟩
    · rw [own.parameters.1]; exact ⟨src,home,k,own⟩
    · exact imports _ _ (.inl other)
  · cases h <;> exact imports _ _ (.inr inherited)

theorem empty : Scope texts {} := by intro k d hit; simp [Declared.Present] at hit

theorem imported {files : Files} (load : files.availableFamilies = .ok inventory) (path : String) :
    Scope files.texts ((files.templateScopes inventory {}).get path) := by
  intro k d hit
  rcases hit with direct_ | ⟨_,_,provider,entry⟩
  · obtain ⟨src,name,stored,_,where_⟩ := ((Parser.Family.Scope.imported_iff load).mp direct_).source
    exact ⟨src,stored,name,where_⟩
  · obtain ⟨src,name,stored,_,where_⟩ := Parser.Family.Scope.defined load provider entry
    exact ⟨src,stored,name,where_⟩

theorem changes (h : Generated path src r) : r.origin.changes = [] := by
  rcases h with control | ⟨_,_,_,_,_,_,result⟩ | ⟨ok,_⟩
  · cases control <;> rfl
  · exact result
  · exact ok

end Authorship

end ViveProofs.Parser.Family
