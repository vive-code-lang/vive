-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Workers.Generated
import ViveProofs.Inference.Package.Workers.Members
import ViveProofs.Inference.Package.Workers.Placement

/-! The local pipeline keeps every requested instance when it
    removes imported stubs and provider adapters. Member ABIs
    leave the instance's private layout intact. -/

namespace ViveProofs.Inference.Package.Workers

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (Inputs PhysicalMembers ABI memberName localBodies)
open ViveProofs.Surface.Emission (Layouts Selected Primary Found)

private theorem adapter_key {i : Inputs} (hit : g ∈ i.adapters p) :
    ∃ pkg mod n, memberName pkg mod n = g.decl.name.text := by
  rw [Inputs.adapters,Array.mem_filter] at hit
  simp only [Bool.and_eq_true,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_flatMap,List.mem_map] at hit
  obtain ⟨m,_,name,_,eq⟩ := hit.2.1
  exact ⟨m.package,m.name,name,eq⟩

private theorem adapter_free (i : Inputs) (p : Pipeline) (key : Reserved n) :
    (Std.HashSet.ofList ((i.adapters p).toList.map (·.decl.name.text))).contains n = false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,Std.HashSet.contains_ofList,List.contains_iff_mem]
  intro h
  obtain ⟨g,seen,eq⟩ := List.mem_map.mp h
  obtain ⟨pkg,mod,n,used⟩ := adapter_key (Array.mem_toList.mp seen)
  exact apart key _ _ _ (used.trans eq)

theorem body_kept (i : Inputs) (h : f ∈ p.checked.functions) (key : Reserved f.decl.name.text) (clear : Clear targets) :
    f ∈ (stage i p targets providers).checked.functions := by
  unfold stage localBodies
  simp only [Array.mem_filter,adapter_free i p key,clear _ key,Bool.not_false,Bool.true_and,and_true]
  exact h

private def put (ls : Layouts) (r : String × ABI) := ls.insert r.1 r.2.layout

private theorem overlay {k : String} (rs : List (String × ABI)) (ls : Layouts) (no : ∀ a, (k,a) ∉ rs) :
    (rs.foldl put ls)[k]? = ls[k]? := by
  induction rs generalizing ls with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih _ (fun a h => no a (.tail _ h))]
    have ne : x.1 ≠ k := by intro eq; exact no x.2 (by simp [←eq])
    simp [put,Std.HashMap.getElem?_insert,ne]

theorem frame_kept (m : PhysicalMembers) (h : m.layouts.contains k = false) (p : Pipeline) (symbol) :
    (m.frames p symbol)[k]? = (p.layouts symbol (fun f => m.layouts.contains f.decl.name.text))[k]? := by
  simp only [PhysicalMembers.frames,Std.HashMap.fold_eq_foldl_toList]
  apply overlay
  intro a has
  have some_ := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp has
  simp [Std.HashMap.contains_eq_isSome_getElem?,some_] at h

theorem Requests.assigned (h : Requests req p first s q log) (c : Job p first s q log call a n f)
    (i : Inputs) (clear : Clear m.layouts) (targets) :
    Selected (frames i m req p targets) f.decl.name.text (physical req i.consumer call n) true := by
  have none_ := clear _ (h.reserved c)
  have initial := h.layout c i.consumer targets (fun k => m.layouts.contains k)
  unfold Selected frames
  rw [frame_kept m none_]
  simpa only [none_,Bool.not_false,Selected] using initial

theorem Requests.primary_group (h : Requests req p first s q log) (c : Job p first s q log call a n f)
    (shared : Clear m.layouts) (jobs : Clear targets)
    (pass : (stage i p targets providers).lowerUnits (frames i m req p targets) = .ok rows) :
    ∃ l d, l.name = physical req i.consumer call n ∧ l.isPrivate = true ∧
      Primary (stage i p targets providers) (frames i m req p targets) f l d ∧ Found rows f.path d :=
  c.lowered (p' := stage i p targets providers) rfl (body_kept i c.member (h.reserved c) jobs)
    (h.assigned c i shared targets) pass

end ViveProofs.Inference.Package.Workers
