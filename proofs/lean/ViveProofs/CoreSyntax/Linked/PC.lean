-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Profile
import ViveProofs.CoreSyntax.Body.Assigned

/-! A PC in a typed procedure identifies one source body row and its
    expansion interval. Its location is that row's original address;
    a fault PC comes from a fault command after any authored label. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Source (Declaration statement)
open Vive.Core (Proc Line)
open Vive.Frontend (Vocabulary Inputs locatedLine)
open Vive.Frontend.Body (start)

def AtPC (v : Vocabulary) (f : Inputs) (d : Declaration) (p : Proc) (i pc : Nat) (row : Line) :=
  Body.Assigned v.types.resolve v.records v.fields (start (Body.header p)) (d.body.map (locatedLine f.path)).toList i pc row

theorem Typed.pc_iff (typed : Typed v f d src p) : p.body[pc]? = some row ↔ ∃ i, AtPC v f d p i pc row := by
  obtain ⟨_,_,frame,run,head⟩ := typed.header
  simp only [AtPC,head]
  exact Body.read_assigned run (by rw [frame.result]; rfl)

theorem AtPC.unique (site : AtPC v f d p i pc row) (other : AtPC v f d p j pc next) :
    i = j ∧ row = next := Body.Assigned.unique site other

theorem AtPC.origin (site : AtPC v f d p i pc row) :
    ∃ ln, d.body[i]? = some ln ∧ row.location = (locatedLine f.path ln).location ∧
      (row.words = ["fault"] → (statement ln.words).2 = ["fault"]) := by
  obtain ⟨line,index,stamp⟩ := Body.Assigned.origin site
  have e : (d.body[i]?.map (locatedLine f.path)) = some line := by simpa using index
  cases hit : d.body[i]? with
  | none => rw [hit] at e; cases e
  | some ln => rw [hit] at e; cases e; exact ⟨ln,rfl,stamp⟩

theorem Typed.fault (typed : Typed v f d src p) (hit : p.body[pc]? = some row) (op : row.words = ["fault"]) :
    ∃ i ln, AtPC v f d p i pc row ∧ d.body[i]? = some ln ∧
      row.location = (locatedLine f.path ln).location ∧ (statement ln.words).2 = ["fault"] := by
  obtain ⟨i,site⟩ := typed.pc_iff.mp hit
  obtain ⟨ln,at_,address,command⟩ := site.origin
  exact ⟨i,ln,site,at_,address,command op⟩

end ViveProofs.CoreSyntax.Linked
