-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Strip
import ViveProofs.Libraries.Slices.Parameter

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

namespace Ends

def args (v pat : View) (out : Option Value) := #[v.slot,pat.slot,out]

abbrev Test (side : Edge) (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) :=
  Parameter.Wrapped side.tag p q fun t => Edge.Worker rs p t ty

abbrev Remove (side : Edge) (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) :=
  Parameter.Wrapped side.tag p q fun t => Strip.Worker rs p t ty

def test? (side : Edge) (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Option (Test side rs p q ty) :=
  Parameter.wrap side.tag p q fun t => Edge.inspect rs p t ty

def remove? (side : Edge) (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Option (Remove side rs p q ty) :=
  Parameter.wrap side.tag p q fun t => Strip.inspect rs p t ty

theorem Test.run (g : Test side rs p q ty) (live : v.Valid g.worker.key) (ok : pat.Valid g.worker.key) :
    Decides p pol q m (args v pat) (side.Matches g.worker.key v pat) := by
  obtain ⟨_,b,ran,yes⟩ := Edge.run g.worker live ok side
  obtain ⟨fuel,done⟩ := g.forward (x := v.slot) (y := pat.slot) ran
  exact ⟨fuel,b,done,yes⟩

theorem Remove.run (g : Remove side rs p q ty) (live : v.Valid g.worker.edge.key) (ok : pat.Valid g.worker.edge.key) :
    Strip.Strips v pat side g.worker.edge.key p pol q m (args v pat) := by
  obtain ⟨_,matched,ran,yes⟩ := Strip.run g.worker live ok side
  obtain ⟨fuel,done⟩ := g.forward (x := v.slot) (y := pat.slot) ran
  exact ⟨fuel,matched,done,yes⟩

end Ends

end ViveProofs.Libraries.Slices
