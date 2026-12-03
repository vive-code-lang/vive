-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Birth.Passing

namespace Vive.Core.Reference.BankLifetime
namespace Birth

open System (Row)
open Scheduler (World privateBanks)
open Table (Flow)
variable {i : Nat} {p : Checked} {q : CheckedProc} {w : World} {rs : Array Row} {args : Slots}

theorem enter (body : Body p q) (arity : args.size = q.decl.args.length) (width : rs.size = args.size) :
    Flow (frame args rs []) w.nextBank
      (frame (entrySlots q args) (privateBanks w rs q.decl.locals.length).1 (pending p q 0))
      (w.nextBank + q.decl.locals.length) := by
  apply Born.extend (width := rs.size) (src := (frame args rs []).get)
    (dst := (frame (entrySlots q args) (privateBanks w rs q.decl.locals.length).1 (pending p q 0)).get)
  intro i y got
  obtain ⟨kept,want,r,at_,rfl⟩ := get.mp got
  by_cases room : i < rs.size
  · rw [untouched room] at at_
    have before : (entrySlots q args)[i]! = args[i]! := by
      simp only [CallInventory.value_eq_join,entrySlots,Array.getElem?_append_left (width ▸ room)]
    rw [before] at want ⊢
    exact .inl (follows kept want at_ (fun e => by have local_ := body.2.1 i e; omega) (.same _))
  · have outside : rs.size ≤ i := by omega
    have inside := (Array.getElem?_eq_some_iff.mp at_).1
    rw [extended_size] at inside
    exact .inr ⟨outside,inside,local_name (r := r) outside at_,unowned (width ▸ outside) _⟩

theorem supplied (body : Body p q) (arity : ids.length = q.decl.args.length)
    (unique : Singular caller ids) (room : ∀ i ∈ ids, i < rs.size) (apart : Away ids skip)
    (values : Picked caller ids args) (size : args.size = ids.length)
    (kept : ∀ i ∉ skip ++ ids, saved[i]! = caller[i]!) :
    Flow (frame caller rs wait skip) w.nextBank
      (Table.pair (frame (entrySlots q args) (privateBanks w (CallSlots.gather rs ids) q.decl.locals.length).1 (pending p q 0))
        (frame saved rs wait (skip ++ ids))) (w.nextBank + q.decl.locals.length) :=
  (dispatch unique room apart values kept).trans ((enter body (size.trans arity) (gatherSize.trans size.symm)).left _)

private theorem index (at_ : (System.initial n).toArray[i]? = some r) : r.bank = i ∧ i < n := by
  have bound := (Array.getElem?_eq_some_iff.mp at_).1
  simp [System.initial] at bound
  simp [System.initial,bound] at at_
  cases at_; exact ⟨rfl,bound⟩

private theorem imported (space : args.size ≤ n) : (frame args (System.initial args.size).toArray []).Valid n := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j x y hi hj same
    obtain ⟨_,_,r,at_,rfl⟩ := get.mp hi
    obtain ⟨_,_,s,seen,rfl⟩ := get.mp hj
    exact (index at_).1.symm.trans (same.trans (index seen).1)
  · rintro x ⟨i,hi⟩
    obtain ⟨_,_,r,at_,rfl⟩ := get.mp hi
    obtain ⟨eq,bound⟩ := index at_
    exact (show r.bank < n from eq ▸ Nat.lt_of_lt_of_le bound space)
  · rintro x ⟨i,hi⟩
    obtain ⟨_,_,r,at_,rfl⟩ := get.mp hi
    intro _ _ _
    exact Nat.lt_succ_self _

theorem initial (body : Body p q) (arity : args.size = q.decl.args.length) (space : args.size ≤ w.nextBank) :
    (frame (entrySlots q args) (privateBanks w (System.initial args.size).toArray q.decl.locals.length).1
      (pending p q 0)).Valid (w.nextBank + q.decl.locals.length) :=
  (enter body arity (by simp [System.initial])).valid (imported space)

end Birth

end Vive.Core.Reference.BankLifetime
