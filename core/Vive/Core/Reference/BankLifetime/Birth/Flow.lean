-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Birth.Positions

namespace Vive.Core.Reference.BankLifetime
open Scheduler (epoch)
namespace Birth

open System (Row)
open Table (Flow)
variable {i j : Nat} {wait next skip born : List Nat} {u v : Option Value} {r t : Row}
variable {ss us : Slots} {rs ts : Array Row}

theorem previous (want : needed next j v) (reserve : j ∈ next → i ∈ wait) (grow : Grows u v) :
    needed wait i u := by
  by_cases here : j ∈ next
  · exact .inl (reserve here)
  obtain ⟨id,ys,live⟩ := owner_of_needed want here
  obtain ⟨xs,rfl,_⟩ := grow id ys live
  exact .inr rfl

theorem since (reserve : j ∈ next → i ∈ wait) (grow : Grows u v) :
    Since (mark r wait i) u (mark r next j) v := by
  refine ⟨rfl,?_,?_⟩
  · dsimp only [mark]
    split <;> split <;> simp_all
  · intro id ys owner
    obtain ⟨xs,prior,extent⟩ := grow id ys owner
    exact .inl ⟨xs,prior,rfl,extent⟩

theorem follows (kept : i ∉ skip) (want : needed next j v) (at_ : rs[i]? = some r)
    (reserve : j ∈ next → i ∈ wait) (grow : Grows ss[i]! v) :
    ∃ x, (frame ss rs wait skip).get i = some x ∧ x.since ⟨mark r next j,v⟩ :=
  ⟨_,present kept (previous want reserve grow) at_,since reserve grow⟩

private theorem starts (pending : i ∈ wait) (now : i ∉ next) (same : r.bank = t.bank) :
    Since (mark r wait i) u (mark t next i) v := by
  refine ⟨same,by simp [mark,pending],fun _ _ _ => .inr ?_⟩
  simp [mark,pending,now,epoch]

def Writes (ss : Slots) (rs : Array Row) (us : Slots) (ts : Array Row) (next born : List Nat) :=
  ∀ (i : Nat) t, needed next i us[i]! → ts[i]? = some t →
    ∃ r, rs[i]? = some r ∧ ((r = t ∧ Grows ss[i]! us[i]!) ∨ (i ∈ born ∧ r.bank = t.bank))

theorem Writes.flow (change : Writes ss rs us ts next born) (reserved : ∀ i ∈ born, i ∈ wait)
    (edge : Edge wait next born) :
    Flow (frame ss rs wait skip) n (frame us ts next skip) n := by
  apply Flow.reindex (s := frame ss rs wait skip) (t := frame us ts next skip) (fun i j => i = j) (fun _ _ _ p q => p.symm.trans q)
  intro i y h
  obtain ⟨kept,want,t,at_,rfl⟩ := get.mp h
  obtain ⟨r,held,payload⟩ := change i t want at_
  rcases payload with ⟨rfl,grow⟩ | ⟨born_,eq⟩
  · obtain ⟨x,prior,rel⟩ := follows kept want held (fun e => (edge _ e).1) grow
    exact ⟨i,x,prior,rfl,rel⟩
  · have before := reserved _ born_
    exact ⟨i,_,present kept (.inl before) held,rfl,starts before (fun e => (edge _ e).2 born_) eq⟩

theorem unchanged (rel : ∀ i ∉ born, Grows ss[i]! us[i]!) : Writes ss rs us rs next born := by
  intro i t _ at_
  refine ⟨t,at_,?_⟩
  by_cases made : i ∈ born
  · exact .inr ⟨made,rfl⟩
  · exact .inl ⟨rfl,rel i made⟩

theorem narrow (subset : ∀ i ∈ next, i ∈ wait) :
    Flow (frame ss rs wait skip) n (frame ss rs next skip) n := by
  apply (unchanged (born := []) (fun _ _ => .same _)).flow (by simp)
  exact fun _ e => ⟨subset _ e,by simp⟩

theorem discharged : Flow (frame ss rs wait skip) n (frame ss rs [] skip) n := narrow (by simp)

theorem writing (apart : ∀ j, i ≠ j → us[j]! = ss[j]!)
    (dest : ∀ r, rs[i]? = some r → needed next i us[i]! → i ∈ born ∧ r.bank = t.bank) :
    Writes ss rs us (rs.set! i t) next born := by
  intro j row needed_ at_
  by_cases here : i = j
  · subst j
    have bound := (Array.getElem?_eq_some_iff.mp at_).1
    simp [Array.set!_eq_setIfInBounds] at bound
    simp [Array.set!_eq_setIfInBounds,bound] at at_
    subst row
    exact ⟨_,getElem?_pos rs i bound,.inr (dest _ (getElem?_pos rs i bound) needed_)⟩
  · simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne here] at at_
    exact ⟨_,at_,.inl ⟨rfl,by rw [apart _ here]; exact .same _⟩⟩

end Birth

end Vive.Core.Reference.BankLifetime
