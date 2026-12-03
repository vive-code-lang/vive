-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Broadcast.Scan

/-! The affected client URIs and the preserved projections of the server during rechecking. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Broadcast
open Vive.Editor State Returned
open Lean (Json)

def touched (changed : Option String) (uri : String) (xs : List Owner) :=
  ∃ x ∈ xs, x.2.uri = uri ∧ affected changed x.1 x.2

theorem touched_cons : touched c uri ((k,f) :: xs) ↔ (f.uri = uri ∧ affected c k f) ∨ touched c uri xs := by
  simp only [touched,List.mem_cons,or_and_right,exists_or,exists_eq_left]

theorem touched_iff {s : Server} : touched c uri s.docs.toList ↔ needs s c uri := by
  constructor
  · rintro ⟨⟨k,f⟩,mem,eq,checked⟩
    exact ⟨k,f,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem,eq,checked⟩
  · rintro ⟨k,f,mem,eq,checked⟩
    exact ⟨(k,f),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr mem,eq,checked⟩

theorem Scan.marked (p : Scan s c xs start u result v) :
    uri ∈ result.1 ↔ uri ∈ start.1 ∨ touched c uri xs := by
  induction p with
  | nil => simp [touched]
  | unchanged clear _ ih => simpa [touched_cons,clear] using ih
  | updated checked _ _ ih =>
    rw [ih,touched_cons,Std.HashSet.mem_insert]
    simp only [beq_iff_eq,checked,and_true]
    simp only [or_assoc,or_left_comm]

theorem Scan.previous (p : Scan s c xs start u result v) : result.2.published = start.2.published := by
  induction p with
  | nil => rfl
  | unchanged _ _ ih | updated _ _ _ ih => exact ih

theorem Scan.project (p : Scan s c xs start u result v) : result.2.project = start.2.project := by
  induction p with
  | nil => rfl
  | unchanged _ _ ih | updated _ _ _ ih => exact ih

def original (s : Server) (xs : List Owner) := ∀ x ∈ xs, s.docs[x.1]? = some x.2

theorem from_server (s : Server) : original s s.docs.toList := by
  rintro ⟨k,f⟩ mem
  exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem

theorem Scan.same (p : Scan s c xs start u result v)
    (all : original s xs) (eq : State.current start.2 = State.current s) : State.current result.2 = State.current s := by
  induction p with
  | nil => exact eq
  | unchanged _ _ ih => exact ih (fun x m => all x (List.mem_cons_of_mem _ m)) eq
  | updated _ review _ ih =>
    exact ih (fun x m => all x (List.mem_cons_of_mem _ m)) (retain eq (all _ List.mem_cons_self) review.identity)


end Broadcast

end ViveProofs.Diagnostics.Editor
