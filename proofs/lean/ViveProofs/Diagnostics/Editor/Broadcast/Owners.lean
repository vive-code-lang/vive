-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Broadcast.Marked

/-! Each indexed owner comes from its unique original key and the matching revalidation step. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Broadcast
open Vive.Editor State Returned
open Lean (Json)

private theorem untouched (p : Scan s c xs start u result v) (absent : k ∉ xs.map Prod.fst) :
    result.2.docs[k]? = start.2.docs[k]? := by
  induction p with
  | nil => rfl
  | unchanged _ _ ih => exact ih (fun hit => absent (List.mem_cons_of_mem _ hit))
  | updated _ _ _ ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    rw [ih absent.2]
    simp [put,Std.HashMap.getElem?_insert,Ne.symm absent.1]

def reviewed (orig : Server) (project : Option Project) (f g : OpenFile) :=
  ∃ mid u v, mid.project = project ∧ State.current mid = State.current orig ∧ Review orig mid f g u v

def outcome (orig : Server) (project : Option Project) (changed : Option String) (k : String) (f g : OpenFile) :=
  if affected changed k f then reviewed orig project f g else g = f

theorem Scan.each (p : Scan s c xs start u result v)
    (all : original s xs) (aligned : State.current start.2 = State.current s)
    (once : (xs.map Prod.fst).Nodup) (file : (k,f) ∈ xs) (initial : start.2.docs[k]? = some f) :
    ∃ g, result.2.docs[k]? = some g ∧ outcome s start.2.project c k f g := by
  induction p with
  | nil => simp at file
  | unchanged quiet rest ih =>
    simp only [List.map_cons,List.nodup_cons] at once
    rcases List.mem_cons.mp file with eq | tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨_,(untouched rest once.1).trans initial,by simp [outcome,quiet]⟩
    · exact ih (fun x mem => all x (List.mem_cons_of_mem _ mem)) aligned once.2 tail initial
  | @updated key old st new_ a b tail_ t v dirty review rest ih =>
    simp only [List.map_cons,List.nodup_cons] at once
    rcases List.mem_cons.mp file with eq | tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have entry := untouched rest once.1
      simp only [put,Std.HashMap.getElem?_insert_self] at entry
      refine ⟨_,entry,?_⟩
      simp only [outcome,dirty,↓reduceIte]
      exact ⟨_,_,_,rfl,aligned,review⟩
    · have diff : key ≠ k := fun e => once.1 (e ▸ List.mem_map.mpr ⟨(k,f),tail,rfl⟩)
      apply ih (fun x mem => all x (List.mem_cons_of_mem _ mem)) (retain aligned (all _ List.mem_cons_self) review.identity) once.2 tail
      simpa [put,Std.HashMap.getElem?_insert,diff] using initial

theorem once (s : Server) : (s.docs.toList.map Prod.fst).Nodup := by
  rw [Std.HashMap.map_fst_toList_eq_keys]
  simpa [List.Nodup] using (Std.HashMap.distinct_keys (m := s.docs))


end Broadcast

end ViveProofs.Diagnostics.Editor
