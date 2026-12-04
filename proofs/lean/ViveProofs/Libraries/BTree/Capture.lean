-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Result
import ViveProofs.Libraries.BTree.Edge.Header

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

open Resident (Reader Family)

def Op.reader (op : Op) : Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => inspect rs p q op⟩

def family : Family := ⟨Op.pair.reader,Op.value.reader,[Op.member.reader,Op.bound.reader,Op.setBound.reader,
  Edge.reader false false,Edge.reader false true,Edge.reader true false,Edge.reader true true]⟩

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

end ViveProofs.Libraries.BTree
