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
import ViveProofs.Libraries.BTree.Mutable.Cursor.Header
import ViveProofs.Libraries.BTree.Mutable.Cursor.Set.Header
import ViveProofs.Libraries.BTree.Retain.Edit.History
import ViveProofs.Libraries.BTree.Retain.Finish.Header
import ViveProofs.Libraries.BTree.Append.Header
import ViveProofs.Libraries.BTree.Divide.Header
import ViveProofs.Libraries.BTree.Pop.Header
import ViveProofs.Libraries.BTree.Remove.Header
import ViveProofs.Libraries.BTree.Insert.Header

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

open Resident (Reader Family)

def Op.reader (op : Op) : Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => inspect rs p q op⟩

def family : Family := ⟨Op.pair.reader, Op.value.reader,
  [Op.copy.reader, Op.member.reader, Op.bound.reader, Op.setBound.reader,
   Edge.reader false false, Edge.reader false true, Edge.reader true false, Edge.reader true true,
   Retain.Finish.reader false, Retain.Finish.reader true, Append.reader false, Append.reader true,
   Divide.reader false, Divide.reader true,
   Pop.reader false false, Pop.reader false true, Pop.reader true false, Pop.reader true true,
   Remove.reader .pair, Remove.reader .value, Remove.reader .key] ++
    Cursor.methods.map Cursor.reader ++ Range.methods.map Range.reader ++ Shared.ops.map Shared.reader ++
    Relations.methods.map Relations.reader ++ Algebra.methods.map Algebra.reader ++ Entry.methods.map Entry.reader ++
    Insert.methods.map Insert.reader ++ Mutable.methods.map Mutable.reader ++ Mutable.Cursor.methods.map Mutable.Cursor.reader ++
    Mutable.Cursor.Set.methods.map Mutable.Cursor.Set.reader ++
    Retain.methods.map (Retain.reader false) ++ Retain.methods.map (Retain.reader true) ++
    Retain.Edit.methods.map Retain.Edit.reader⟩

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
  | copy => exact g.extra Op.copy.reader (by simp [family]) name
  | member => exact g.extra Op.member.reader (by simp [family]) name
  | bound => exact g.extra Op.bound.reader (by simp [family]) name
  | setBound => exact g.extra Op.setBound.reader (by simp [family]) name

theorem Verified.edge (g : Verified rs p q) (set last : Bool) (name : q.decl.sourceName = Edge.name set last) :
    Nonempty (Edge.Header rs p q set last) :=
  g.extra (Edge.reader set last) (by cases set <;> cases last <;> simp [family]) name

private theorem listed {op : α} {ops : List α} (f : α → Reader) (h : op ∈ ops) : f op ∈ ops.map f :=
  List.mem_map.mpr ⟨op,h,rfl⟩

theorem Verified.cursor (g : Verified rs p q) (m : Cursor.Method) (name : q.decl.sourceName = m.name) :
    Nonempty (Cursor.Header rs p q m) :=
  g.extra (Cursor.reader m) (by simp only [family,List.mem_append,listed Cursor.reader m.listed,or_true,true_or]) name

theorem Verified.range_ (g : Verified rs p q) (m : Range.Method) (name : q.decl.sourceName = m.name) :
    Nonempty (Range.Header rs p q m) :=
  g.extra (Range.reader m) (by simp only [family,List.mem_append,listed Range.reader m.listed,or_true,true_or]) name

theorem Verified.shared (g : Verified rs p q) (op : Shared.Op) (known : op ∈ Shared.ops) (name : q.decl.sourceName = op.name) :
    Nonempty (Shared.Header rs p q op) :=
  g.extra (Shared.reader op) (by simp only [family,List.mem_append,listed Shared.reader known,or_true,true_or]) name

theorem Verified.relation (g : Verified rs p q) (op : Relations.Test) (name : q.decl.sourceName = op.name) :
    Nonempty (Relations.Header rs p q op) :=
  g.extra (Relations.reader op) (by simp only [family,List.mem_append,listed Relations.reader op.listed,or_true,true_or]) name

theorem Verified.algebra (g : Verified rs p q) (op : Algebra.Method) (name : q.decl.sourceName = op.name) :
    Nonempty (Algebra.Header rs p q op) :=
  g.extra (Algebra.reader op) (by simp only [family,List.mem_append,listed Algebra.reader op.listed,or_true,true_or]) name

theorem Verified.ticket (g : Verified rs p q) (op : Entry.Method) (name : q.decl.sourceName = op.name) :
    Nonempty (Entry.Header rs p q op) :=
  g.extra (Entry.reader op) (by simp only [family,List.mem_append,listed Entry.reader op.listed,or_true,true_or]) name

theorem Verified.mutable (g : Verified rs p q) (op : Mutable.Method) (name : q.decl.sourceName = op.name) :
    Nonempty (Mutable.Header rs p q op) :=
  g.extra (Mutable.reader op) (by simp only [family,List.mem_append,listed Mutable.reader op.listed,or_true,true_or]) name

theorem Verified.visit (g : Verified rs p q) (op : Mutable.Cursor.Method) (name : q.decl.sourceName = op.name) :
    Nonempty (Mutable.Cursor.Header rs p q op) :=
  g.extra (Mutable.Cursor.reader op) (by simp only [family,List.mem_append,listed Mutable.Cursor.reader op.listed,or_true,true_or]) name

theorem Verified.setVisit (g : Verified rs p q) (op : Mutable.Cursor.Set.Method) (name : q.decl.sourceName = op.name) :
    Nonempty (Mutable.Cursor.Set.Header rs p q op) :=
  g.extra (Mutable.Cursor.Set.reader op) (by simp only [family,List.mem_append,listed Mutable.Cursor.Set.reader op.listed,or_true,true_or]) name

theorem Verified.retain (g : Verified rs p q) (set : Bool) (op : Retain.Method) (name : q.decl.sourceName = op.name set) :
    Nonempty (Retain.Header rs p q set op) := by
  refine g.extra (Retain.reader set op) ?_ name
  cases set <;> simp only [family,List.mem_append,
    listed (Retain.reader false) op.listed,listed (Retain.reader true) op.listed,or_true,true_or]

theorem Verified.filterEdit (g : Verified rs p q) (op : Retain.Edit.Method) (name : q.decl.sourceName = op.name) :
    Nonempty (Retain.Edit.Header rs p q op) :=
  g.extra (Retain.Edit.reader op) (by simp only [family,List.mem_append,listed Retain.Edit.reader op.listed,or_true]) name

theorem Verified.filterFinish (g : Verified rs p q) (set : Bool) (name : q.decl.sourceName = Retain.Finish.name set) :
    Nonempty (Retain.Finish.Header rs p q set) :=
  g.extra (Retain.Finish.reader set) (by cases set <;> simp [family]) name

theorem Verified.append (g : Verified rs p q) (set : Bool) (name : q.decl.sourceName = Append.name set) :
    Nonempty (Append.Header rs p q set) :=
  g.extra (Append.reader set) (by cases set <;> simp [family]) name

theorem Verified.splitOff (g : Verified rs p q) (set : Bool) (name : q.decl.sourceName=Divide.name set) :
    Nonempty (Divide.Header rs p q set) :=
  g.extra (Divide.reader set) (by cases set <;> simp [family]) name

theorem Verified.pop (g : Verified rs p q) (set last : Bool) (name : q.decl.sourceName = Pop.name set last) :
    Nonempty (Pop.Header rs p q set last) :=
  g.extra (Pop.reader set last) (by cases set <;> cases last <;> simp [family]) name

theorem Verified.remove (g : Verified rs p q) (op : Remove.Kind) (name : q.decl.sourceName=op.name) :
    Nonempty (Remove.Header rs p q op) :=
  g.extra (Remove.reader op) (by cases op <;> simp [family]) name

theorem Verified.insert (g : Verified rs p q) (op : Insert.Method) (name : q.decl.sourceName=op.name) :
    Nonempty (Insert.Header rs p q op) :=
  g.extra (Insert.reader op) (by simp only [family,List.mem_append,listed Insert.reader op.listed,or_true,true_or]) name

end ViveProofs.Libraries.BTree
