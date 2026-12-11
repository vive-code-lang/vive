-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Capture
import ViveProofs.Libraries.BTree.Into.Projection.Header

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

open Resident (Family)

def family : Family := ⟨reader .init,reader .length,(methods.drop 2).map reader ++ Projection.methods.map Projection.reader⟩

abbrev applies := family.applies
abbrev Verified := family.Verified
abbrev Certificate := family.Certificate
abbrev check := family.check
abbrev certify := family.certify

theorem Verified.found (g : Verified rs p q) (m : Method) (name : q.decl.sourceName = m.name) :
    Nonempty (Header rs p q m) := by
  by_cases a : m = .init
  · subst m; exact g.natural name
  by_cases b : m = .length
  · subst m; exact g.byOrder name
  have in_ : m ∈ methods.drop 2 := by
    have h := m.listed
    change m ∈ Method.init :: Method.length :: methods.drop 2 at h
    simpa only [List.mem_cons,a,b,false_or] using h
  exact g.extra (reader m) (List.mem_append_left _ (List.mem_map.mpr ⟨m,in_,rfl⟩)) name

theorem Verified.projected (g : Verified rs p q) (m : Projection.Method) (name : q.decl.sourceName = m.name) :
    Nonempty (Projection.Header rs p q m) :=
  g.extra (Projection.reader m) (List.mem_append_right _ (List.mem_map.mpr ⟨m,m.listed,rfl⟩)) name

end Into

end ViveProofs.Libraries.BTree
