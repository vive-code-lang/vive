-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Motion.Batch
import ViveProofs.Renderer.Views.Loans.Resumption
import ViveProofs.Renderer.Views.Effects

/-! Allocating or updating a private word preserves ordinary
    objects, physical width invariants, all pinned loans and
    the footprint of the caller's writable views. -/
namespace ViveProofs.Renderer.Views.Motion
open Vive C.Views C.Views.Motion
open C.Scalar (Expr Place)
open C.Scalar.Motion (Need Memo)
variable {vars : Vars} {s t : Slots} {n d : Need}

theorem Retains.storage (ok : Retains vars s t) (st : Resident n_ vars m args s)
    (room : ∀ {i : Nat} {v}, args[i]? = some (some v) → Required (some ⟨n_,vars⟩) i v → i < vars.length) :
    Resident n_ vars m args t := by
  refine ⟨st.width,ok.space,?_⟩
  intro i v h req
  rw [ok.ordinary i (room h req)]
  exact st.paired h req

theorem Retains.pinned {w : Worker} (ok : Retains w.vars s t) (pins : Loans.Pinned w loc s) : Loans.Pinned w loc t := by
  constructor
  intro i k v h
  have pin := pins.bound (ok.loans h)
  exact ⟨pin.local_,pin.owns,pin.primary,by rw [readWord,ok.ordinary _ pin.primary]; exact pin.live,pin.held⟩

theorem Retains.normalized (ok : Retains vars s t) (norm : Normalized vars s) : Normalized vars t := by
  intro i x hit low
  have bound : i < vars.length := by
    by_cases h : i < vars.length
    · exact h
    · simp [word32,List.getElem?_eq_none (Nat.le_of_not_gt h)] at low
  rw [ok.ordinary _ bound] at hit
  exact norm hit low

theorem Retains.footprint (ok : Retains vars s t) (h : footprint vars t r i) : footprint vars s r i := by
  obtain ⟨j,v,edit,hit,contents⟩ := h
  obtain ⟨_,decl,_⟩ := Option.map_eq_some'.mp edit
  exact ⟨j,v,edit,(ok.ordinary j (List.getElem?_eq_some_iff.mp decl).1).symm.trans hit,contents⟩

end ViveProofs.Renderer.Views.Motion
