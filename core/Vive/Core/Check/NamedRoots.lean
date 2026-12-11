-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.FrameBoundary
import Vive.Core.Typing.Frame
import Vive.Core.Result

namespace Vive.Core.Check

open Result Typing

private theorem map_to {xs : List α} {f : α → Result β} {g : α → β}
    (rel : ∀ x ∈ xs, ∀ y, f x = .ok y → y = g x) (hit : xs.mapM f = .ok ys) : ys = xs.map g := by
  induction xs generalizing ys with
  | nil => exact (Except.ok.inj hit).symm
  | cons x xs ih =>
    rw [List.mapM_cons] at hit
    obtain ⟨y,hy,hit⟩ := bind_ok hit
    obtain ⟨zs,hz,hit⟩ := bind_ok hit
    cases Except.ok.inj hit
    rw [rel x List.mem_cons_self _ hy, ih (fun a mem => rel a (List.mem_cons_of_mem _ mem)) hz]
    rfl

theorem origin_map {o : LoanOrigin α β} {f : α → Result γ} {g : α → γ} {project : β → δ}
    (rel : ∀ x ∈ o.roots, ∀ y, f x = .ok y → y = g x) (hit : o.mapM f project = .ok value) :
    value = Id.run (o.mapM (pure ∘ g) project) := by
  cases o <;> simp only [LoanOrigin.mapM] at hit ⊢
  case exact a p =>
    obtain ⟨x,hx,hit⟩ := bind_ok hit
    rw [rel a (by simp [LoanOrigin.roots]) _ hx] at hit
    exact (Except.ok.inj hit).symm
  case product a b =>
    obtain ⟨x,hx,hit⟩ := bind_ok hit
    obtain ⟨y,hy,hit⟩ := bind_ok hit
    rw [rel a (by simp [LoanOrigin.roots]) _ hx,rel b (by simp [LoanOrigin.roots]) _ hy] at hit
    exact (Except.ok.inj hit).symm
  case alternatives a b rest =>
    obtain ⟨x,hx,hit⟩ := bind_ok hit
    obtain ⟨y,hy,hit⟩ := bind_ok hit
    obtain ⟨ys,hys,hit⟩ := bind_ok hit
    rw [rel a (by simp [LoanOrigin.roots]) _ hx,rel b (by simp [LoanOrigin.roots]) _ hy,
      map_to (fun i mem => rel i (by simp [LoanOrigin.roots,mem])) hys] at hit
    rw [List.mapM_id]
    exact (Except.ok.inj hit).symm

def names (d : Proc) := d.slots.map (·.name)

theorem declaredLoan_eq (decl : s.origins = some o) (hit : declaredLoan d o = .ok v)
    (eq : ∀ n ∈ o.roots, (names d).idxOf n = publicNames.idxOf n) :
    origins publicNames id s = some v := by
  have f := origin_map (fun n m i h => ((slotIndex_iff _ _ _).mp h).2.trans (eq n m)) hit
  rw [origins,decl,f]; rfl

def initialState (ns : List String) (s : Slot) : SlotState :=
  if s.live then (origins ns id s).elim .live .loan else .vacant

theorem entrySlot_eq {slot : Slot} (hit : entrySlot d slot = .ok v)
    (eq : ∀ n ∈ slot.roots, (names d).idxOf n = publicNames.idxOf n) : v = initialState publicNames slot := by
  unfold entrySlot at hit
  cases hl : slot.live
  · simp [hl,pure,Except.pure,initialState] at hit ⊢
    exact hit.symm
  cases ho : slot.origins
  · simp [hl,ho,bind,Except.bind,pure,Except.pure,initialState,origins] at hit ⊢
    exact hit.symm
  simp only [hl,Bool.not_true,Bool.false_eq_true,↓reduceIte,ho,pure_bind] at hit
  rename_i roots
  obtain ⟨o,h,hit⟩ := bind_ok hit
  have found : declaredLoan d roots = .ok o := by
    cases got : declaredLoan d roots <;> simp [got,Except.mapError] at h
    rw [h]
  rw [initialState,hl,if_pos rfl,declaredLoan_eq ho found (by simpa [Slot.roots,ho] using eq)]
  exact (Except.ok.inj hit).symm

theorem entry_eq {g : Env} : entry g = g.slots.map (initialState (names g.caller)) := by
  apply Array.ext
  · simp [entry]
  intro i h k
  have inside : i < g.slots.size := by simpa [entry] using h
  simp [entry,initialState,Env.roots,Env.slot,names,inside]

theorem entrySlot_map (hit : d.slots.toArray.mapM (entrySlot d) = .ok v)
    (eq : ∀ s ∈ d.slots, ∀ n ∈ s.roots, (names d).idxOf n = publicNames.idxOf n) :
    v = d.slots.toArray.map (initialState publicNames) := by
  rw [Array.mapM_eq_mapM_toList,List.toList_toArray] at hit
  obtain ⟨xs,h,k⟩ := bind_ok hit
  rw [map_to (fun s m _ e => entrySlot_eq e (eq s m)) h] at k
  simpa using (Except.ok.inj k).symm

end Vive.Core.Check
