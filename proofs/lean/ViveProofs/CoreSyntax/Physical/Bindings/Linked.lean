-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bindings.Binding
import ViveProofs.CoreSyntax.Linked.Rows
import ViveProofs.CoreSyntax.Linked.Source

/-! The linked method binding list corresponds pointwise to the
    authored headers and their declaring module identities. -/
namespace ViveProofs.CoreSyntax.Physical.Bindings
open Vive.Core (TypeScope MethodBinding Line)
open Vive.Source (Module Declaration)
open Vive.Frontend (Inputs parseModule readBinding readBindings declarations locatedLine)
open Linked (RowKind Plan)
open Types (Each each_iff)

def inputRows (fs : List Inputs) := fs.flatMap fun f => f.bindings.toList.map (f.path,·)
def sourceRows (ms : List Module) := ms.flatMap fun m => (RowKind.binding.lines m).map (m.file.getD "",·)

def Collection (scope : TypeScope) := Each fun (r : String × Line) => Binding scope r.1 r.2

private theorem source_rows {ms : List Module} (ok : ms.mapM parseModule = .ok fs) :
    inputRows fs = sourceRows ms := by
  have all := (each_iff _).mp ok
  clear ok
  unfold inputRows sourceRows
  induction all with
  | nil => rfl
  | @cons m f _ _ parse _ ih =>
    have loc := (Linked.inventory parse).1
    have rows : f.bindings.toList = RowKind.binding.lines m := RowKind.binding.inventory parse
    simp only [List.flatMap_cons,rows,loc,ih]

theorem retained (ok : Layouts.Retains ms ns) : sourceRows ns = sourceRows ms := by
  unfold sourceRows
  induction ok with
  | nil => rfl
  | cons first _ ih => simp only [List.flatMap_cons,RowKind.binding.same first,first.file,ih]

private theorem located (resolve : Vive.Frontend.Header.Resolve) (path : String) (xs : List Line) :
    (xs.map (path,·)).mapM (fun row => readBinding resolve row.1 row.2) = xs.mapM (readBinding resolve path) := by
  induction xs <;> simp [List.mapM_cons, *]

private theorem flat (resolve : Vive.Frontend.Header.Resolve) (files : List Inputs) :
    readBindings resolve files = (inputRows files).mapM fun row => readBinding resolve row.1 row.2 := by
  unfold inputRows readBindings
  induction files with
  | nil => rfl
  | cons file tail ih =>
    simp only [List.flatMapM_cons,List.flatMap_cons,List.mapM_append,located,ih]

theorem read_iff (scope : TypeScope) :
    readBindings scope.resolve files = .ok bindings ↔ Collection scope (inputRows files) bindings := by
  rw [flat,each_iff]
  exact ⟨fun h => h.imp fun _ _ _ e => binding scope e,fun h => h.imp fun _ _ _ e => e.read⟩

theorem plan (h : Plan modules files scope out) : Collection scope.types (sourceRows modules) out.program.bindings := by
  rw [←source_rows h.sources]
  exact (read_iff _).mp h.methods

theorem collected (h : declarations modules = .ok out) :
    ∃ scope, Collection scope (sourceRows modules) out.program.bindings := by
  obtain ⟨_,_,v,layout,ready⟩ := Linked.declarations_iff.mp h
  rw [←retained (Layouts.resolve layout)]
  exact ⟨v.types,plan ready⟩

def Source (scope : TypeScope) (ms : List Module) (out : MethodBinding) :=
  ∃ m ∈ ms, ∃ d ∈ m.declarations.toList,
    Binding scope (m.file.getD "") (locatedLine (m.file.getD "") d.header) out

theorem Collection.member (h : Collection scope (sourceRows ms) bs) : b ∈ bs ↔ Source scope ms b := by
  constructor
  · intro mem
    obtain ⟨_,row,read⟩ := h.right mem
    obtain ⟨m,unit_,pos⟩ := List.mem_flatMap.mp row
    obtain ⟨ln,hit,rfl⟩ := List.mem_map.mp pos
    obtain ⟨d,in_,_,rfl⟩ := RowKind.binding.member.mp hit
    exact ⟨m,unit_,d,in_,read⟩
  · rintro ⟨m,mem,d,member,decl⟩
    let path := m.file.getD ""
    let ln := locatedLine path d.header
    have tag : d.header.words.head? = some "bind" := by
      obtain ⟨_,_,_,_,words,_⟩ := decl
      exact congrArg List.head? words
    have row : (path,ln) ∈ sourceRows ms := List.mem_flatMap.mpr ⟨m,mem,
      List.mem_map.mpr ⟨ln,RowKind.binding.member.mpr ⟨d,member,tag,rfl⟩,rfl⟩⟩
    obtain ⟨_,hit,actual⟩ := h.left row
    cases Except.ok.inj (decl.read.symm.trans (Binding.read actual))
    exact hit

theorem member_iff (h : declarations modules = .ok out) :
    ∃ scope, ∀ b, b ∈ out.program.bindings ↔ Source scope modules b := by
  obtain ⟨scope,entries⟩ := collected h
  exact ⟨scope,fun _ => entries.member⟩

end ViveProofs.CoreSyntax.Physical.Bindings
