-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.Collection
import ViveProofs.CoreSyntax.Physical.Bytes.Inventory
import ViveProofs.CoreSyntax.Linked.Source

/-! Recover bytefield declarations through the complete linked
    frontend, including the original headers before layout resolution. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteFields)
open Vive.Source (Module Declaration)
open Vive.Frontend (Inputs Vocabulary SourceDeclarations locatedLine)
open Layouts (Matches SameDecl SameUnit Retains)
open Linked (Plan)

theorem vocabulary (h : Vive.Frontend.vocabulary files = .ok scope) :
    Collection (files.flatMap (·.byteFields.toList)) scope.fields := by
  unfold Vive.Frontend.vocabulary at h
  repeat' obtain ⟨_,_,h⟩ := Vive.Core.Result.bind_ok h
  cases h
  apply collect_iff.mp
  assumption

theorem plan (h : Plan modules files scope out) : Collection (modules.flatMap lines) out.byteLayouts := by
  rw [←inventories h.sources,h.layouts]
  exact vocabulary h.types

private theorem original_same (h : Matches SameDecl ds es) :
    es.filterMap (original path) = ds.filterMap (original path) := by
  induction h with
  | nil => rfl
  | @cons a b _ _ hd _ ih =>
    have eq : original path b = original path a := by rw [original,hd.header,original]
    cases src : original path a <;> simp [src,eq,ih]

theorem retained (h : Retains ms ns) : ns.flatMap lines = ms.flatMap lines := by
  induction h with
  | nil => rfl
  | @cons a b _ _ hd _ ih =>
    have eq : lines b = lines a := by rw [lines,lines,hd.file,original_same hd.decls]
    simp [eq,ih]

theorem collection (h : Vive.Frontend.declarations modules = .ok out) :
    Collection (modules.flatMap lines) out.byteLayouts := by
  obtain ⟨_,_,_,step,ready⟩ := Linked.declarations_iff.mp h
  rw [←retained (Layouts.resolve step)]
  exact plan ready

def Source (modules : List Module) (l : ByteFields) :=
  ∃ m ∈ modules, ∃ d ∈ m.declarations.toList, ByteDeclaration d.header.words l

theorem member_iff (h : Vive.Frontend.declarations modules = .ok out) :
    l ∈ out.byteLayouts ↔ Source modules l := by
  rw [(collection h).member]
  simp only [List.mem_flatMap, lines_member]
  constructor
  · rintro ⟨_,⟨m,member,d,dmem,_,rfl⟩,source⟩
    exact ⟨m,member,d,dmem,source⟩
  · rintro ⟨m,member,d,dmem,source⟩
    have tag : d.header.words.head? = some "bytefields" := by
      obtain ⟨_,_,spell,_⟩ := source
      rw [spell]
      rfl
    exact ⟨locatedLine (m.file.getD "") d.header,⟨m,member,d,dmem,tag,rfl⟩,source⟩

theorem unique (h : Vive.Frontend.declarations modules = .ok out)
    (a : Source modules x) (b : Source modules y) (same : x.name = y.name) : x = y :=
  (collection h).unique ((member_iff h).mpr a) ((member_iff h).mpr b) same

end ViveProofs.CoreSyntax.Physical.Bytes
