-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Motion.Values

namespace ViveProofs.Renderer.Objects.Motion
open Vive.C.Objects.Motion
open Vive.C.Objects.Machine (Vars Slots)
open Vive.C.Scalar (Place Expr)
open Vive.C.Scalar.Motion (sources Memo Need)
open Renderer.Motion (cell)
open Words (number)

open Vive.C.Scalar (Actual Invocation)
open Vive.C.Objects.Group (routes bindActual Route)
open Vive.C.Objects.Machine (index)
variable {vs formals : Vars} {s t : Slots} {rs : List Route} {site : Invocation}

private theorem bound (args : List Actual) (vars : Vars)
    (placed : (args.zip vars).mapM (fun (a,v) => bindActual vs a v) = some rs) (used : r ∈ rs) :
    ∃ a ∈ args, a.pointer = r.pointer ∧ index vs a.place = some r.slot := by
  induction args generalizing rs vars with
  | nil => cases Option.some.inj placed; cases used
  | cons a xs ih =>
    cases vars with
    | nil => cases Option.some.inj placed; cases used
    | cons v vs' =>
      rw [List.zip_cons_cons,List.mapM_cons] at placed
      obtain ⟨u,one,rest⟩ := Option.bind_eq_some.mp placed
      obtain ⟨tail,other,done⟩ := Option.bind_eq_some.mp rest
      cases Option.some.inj done
      rcases List.mem_cons.mp used with rfl|more
      · simp [bindActual,Option.bind_eq_some,guard] at one
        obtain ⟨i,loc,_,_,_,_,_,rfl⟩ := one
        exact ⟨a,List.mem_cons_self,rfl,loc⟩
      · obtain ⟨y,mem,hit⟩ := ih vs' other more
        exact ⟨y,List.mem_cons_of_mem _ mem,hit⟩

private theorem routed (made : routes vs formals site = some rs) (used : r ∈ rs) :
    ∃ a ∈ site.args, a.pointer = r.pointer ∧ index vs a.place = some r.slot := by
  obtain ⟨_,_,body⟩ := Option.bind_eq_some.mp made
  obtain ⟨_,map_,tail⟩ := Option.bind_eq_some.mp body
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp tail
  cases Option.some.inj ok
  exact bound site.args formals map_ used

theorem separate (made : routes vs formals site = some rs) (ok : Untouched vs site p) :
    Kept vs s (Vive.C.Objects.Group.restore s t rs) p := by
  cases pos : index vs p with
  | none => simp [Kept,Vive.C.Objects.Machine.get,pos]
  | some i =>
    have h : rs.zipIdx.find? (fun (r,_) => r.slot == i && r.pointer) = none := by
      apply List.find?_eq_none.mpr
      rintro ⟨r,j⟩ inside found
      have used : r ∈ rs := by rw [(List.mem_zipIdx inside).2.2]; exact List.getElem_mem _
      obtain ⟨a,mem,ptr,at_⟩ := routed made used
      obtain ⟨rfl,on⟩ := (by simpa using found : r.slot = i ∧ r.pointer = true)
      exact ok a mem (ptr.trans on) (at_.trans pos.symm)
    simp only [Kept,Vive.C.Objects.Machine.get,pos,Option.bind_some,Vive.C.Objects.Group.restore,Array.getElem?_ofFn]
    by_cases bound : i < s.size
    · simp [bound,h]
    · simp [bound,Array.getElem?_eq_none_iff.mpr (by omega : s.size ≤ i)]

theorem lends (before : Ready vs s cache n) (keep : Lends vs site n k) (made : routes vs formals site = some rs) :
    Ready vs (Vive.C.Objects.Group.restore s t rs) cache k :=
  updated before keep (fun _ h => separate made h) (fun _ h => h.elim)

end ViveProofs.Renderer.Objects.Motion
