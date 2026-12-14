-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Output.Refusal
import ViveProofs.Parser.Family.Scope.Resolution

/-! Generated source maps at the actual output ordinal. The
    physical source file, template row and column changes come
    from the selected definition or static table. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (RowOrigin ExpandedRow)
open Collection (site Origin)
open CoreSyntax.Comments (Input)

namespace Output

def Located (source authored : String) (origin : RowOrigin) (row : ExpandedRow) :=
  ∃ raw ps, (source.splitOn "\n")[origin.number-1]? = some raw ∧ raw.length = authored.length ∧
    row.origin.number = origin.number ∧ row.origin.file = origin.file ∧ Assembly.Mapping authored origin row ps

theorem NamedRow.located (h : NamedRow use pad which i out) (source : Origin path text key use.family) (live : i < use.family.body.size) :
    Located text use.family.body[i] (site use.family i use.keys (some use.bindings)) out := by
  obtain ⟨raw,hit,width,_⟩ := source.member live
  obtain ⟨ps,_,mapped⟩ := (h.plan source live).mapping
  exact ⟨raw,ps,hit,width.symm,h.origin.2,h.origin.1,mapped.authored⟩

def selectedSite (b : Vive.Surface.Frame.StaticBlock) (vs : Array String) (j : Nat) :=
  b.body.slot j (Vive.Surface.Frame.Substitution.environment b.family.names vs)

theorem SelectedRow.located (h : SelectedRow file b vs j out) (region : Block file lines start b)
    (input : Input text lines) (live : j < b.body.rows.size) :
    Located text b.body.rows[j] (selectedSite b vs j) out := by
  obtain ⟨ps,_,mapped⟩ := (h.plan live).mapping
  obtain ⟨_,_,_,body⟩ := region
  obtain ⟨raw,hit,width⟩ := body.authored input live
  exact ⟨raw,ps,hit,width.symm,h.origin.2,h.origin.1,mapped⟩

theorem Named.provider (h : Named u line rows) (loaded : Scope.Resolved files caller text u.name u.family)
    (stored : (caller,text) ∈ files.texts) :
    ∃ src, (u.family.file,src) ∈ files.texts ∧ (∃ key, Origin u.family.file src key u.family) ∧
      ∀ j, (live : j < u.family.body.size) → ∃ r, rows[j+1]? = some r ∧
        NamedRow u "" (some line) j r ∧ Located src u.family.body[j] (site u.family j u.keys (some u.bindings)) r := by
  obtain ⟨src,member,key,origin⟩ := loaded.authored stored
  refine ⟨src,member,⟨key,origin⟩,?_⟩
  intro j live
  obtain ⟨r,hit,record⟩ := h.member live
  exact ⟨r,hit,record,record.located origin live⟩

theorem Selection.source (h : Selection file b rows) (region : Block file lines start b) (input : Input text lines)
    (lookup : rows[k]? = some r) :
    Boundary b r ∨ ∃ i j, ∃ (vi : i < b.family.rows.size) (live : j < b.body.rows.size), k = i*width b+1+j ∧
      SelectedRow file b b.family.rows[i] j r ∧ Located text b.body.rows[j] (selectedSite b b.family.rows[i] j) r := by
  rcases h.origin lookup with control | ⟨i,j,_,value,live,index,read,_⟩
  · exact .inl control
  · obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp value
    exact .inr ⟨i,j,hi,live,index,read,read.located region input live⟩

end Output

end ViveProofs.Parser.Family
