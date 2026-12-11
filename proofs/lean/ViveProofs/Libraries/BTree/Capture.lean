-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Capture
import ViveProofs.Libraries.BTree.Result
import ViveProofs.Libraries.BTree.Edge.Header
import ViveProofs.Libraries.BTree.Cursor.Header
import ViveProofs.Libraries.BTree.Shared.Header
import ViveProofs.Libraries.BTree.Relations.Header
import ViveProofs.Libraries.BTree.Algebra.Header
import ViveProofs.Libraries.BTree.Entry.Header
import ViveProofs.Libraries.BTree.Mutable.Header

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

open Resident (Reader Family)

def Op.reader (op : Op) : Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => inspect rs p q op⟩

def family : Family := ⟨Op.pair.reader,Op.value.reader,[Op.member.reader,Op.bound.reader,Op.setBound.reader,
  Edge.reader false false,Edge.reader false true,Edge.reader true false,Edge.reader true true] ++ Cursor.methods.map Cursor.reader ++
    (Range.methods.map Range.reader ++ (Shared.ops.map Shared.reader ++ (Relations.methods.map Relations.reader ++ (Algebra.methods.map Algebra.reader ++ (Entry.methods.map Entry.reader ++ Mutable.methods.map Mutable.reader)))))⟩

abbrev applies := family.applies
abbrev Verified := family.Verified
abbrev Certificate := family.Certificate
abbrev check := family.check
abbrev certify := family.certify

theorem Verified.found (g : Verified rs p q) (op : Op) (name : q.decl.sourceName = op.name) :
    Nonempty (Header rs p q op) := by
  cases op with
  | pair => exact g.natural name
  | value => exact g.byOrder name
  | member => exact g.extra Op.member.reader (by simp [family]) name
  | bound => exact g.extra Op.bound.reader (by simp [family]) name
  | setBound => exact g.extra Op.setBound.reader (by simp [family]) name

theorem Verified.edge (g : Verified rs p q) (set last : Bool) (name : q.decl.sourceName = Edge.name set last) :
    Nonempty (Edge.Header rs p q set last) :=
  g.extra (Edge.reader set last) (by cases set <;> cases last <;> simp [family]) name

theorem Verified.cursor (g : Verified rs p q) (m : Cursor.Method) (name : q.decl.sourceName = m.name) :
    Nonempty (Cursor.Header rs p q m) :=
  g.extra (Cursor.reader m) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨m,m.listed,rfl⟩))) name

theorem Verified.range_ (g : Verified rs p q) (m : Range.Method) (name : q.decl.sourceName = m.name) :
    Nonempty (Range.Header rs p q m) :=
  g.extra (Range.reader m) (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨m,m.listed,rfl⟩))) name

theorem Verified.shared (g : Verified rs p q) (op : Shared.Op) (known : op ∈ Shared.ops) (name : q.decl.sourceName = op.name) :
    Nonempty (Shared.Header rs p q op) :=
  g.extra (Shared.reader op) (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨op,known,rfl⟩)))) name

theorem Verified.relation (g : Verified rs p q) (op : Relations.Test) (name : q.decl.sourceName = op.name) :
    Nonempty (Relations.Header rs p q op) :=
  g.extra (Relations.reader op) (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨op,op.listed,rfl⟩))))) name

theorem Verified.algebra (g : Verified rs p q) (op : Algebra.Method) (name : q.decl.sourceName = op.name) :
    Nonempty (Algebra.Header rs p q op) :=
  g.extra (Algebra.reader op) (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨op,op.listed,rfl⟩)))))) name

theorem Verified.ticket (g : Verified rs p q) (op : Entry.Method) (name : q.decl.sourceName = op.name) :
    Nonempty (Entry.Header rs p q op) :=
  g.extra (Entry.reader op) (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨op,op.listed,rfl⟩))))))) name

theorem Verified.mutable (g : Verified rs p q) (op : Mutable.Method) (name : q.decl.sourceName = op.name) :
    Nonempty (Mutable.Header rs p q op) :=
  g.extra (Mutable.reader op) (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨op,op.listed,rfl⟩))))))) name

end ViveProofs.Libraries.BTree
