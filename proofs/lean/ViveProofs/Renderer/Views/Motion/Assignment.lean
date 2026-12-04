-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Motion.Record
import ViveProofs.Renderer.Motion.Rebase

/-! An ordinary assignment preserves the required private cells and
    may establish a rebased affine equation. A reload also records
    the identity between its private source and ordinary destination. -/
namespace ViveProofs.Renderer.Views.Motion
open Vive C.Views C.Views.Motion
open C.Scalar (Expr Place)
open C.Scalar.Motion (Need Memo)
variable {vars : Vars} {s t : Slots} {n d : Need}

open C.Scalar.Motion (bump)
open C.Views.Loans (touched)
variable {p : Place} {e : Expr}

theorem stablePut (writes : ∀ i, C.Views.number? vars p = some i → touched vars b i)
    (ran : putWord vars s p v = some t) : Stable vars b s t := by
  obtain ⟨i,hit,rest⟩ := Option.bind_eq_some.mp ran
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp rest
  cases eq
  exact changed (writes _ hit)

theorem actual (place_ : ordinary vars p) (wrote : putWord vars s p v = some t) :
    addr vars p < s.size ∧ t = s.set! (addr vars p) (some (.word v)) := by
  obtain ⟨num,size⟩ := wide (position place_)
  by_cases h : addr vars p < s.size <;> simp [putWord,num,guard,size,convert,h] at wrote
  · exact ⟨h,wrote.symm⟩
  · cases wrote

theorem output (place_ : ordinary vars p) (wrote : putWord vars s p v = some t) :
    store vars t (addr vars p) = some (scalar v) := by
  obtain ⟨bound,rfl⟩ := actual place_ wrote
  rw [assigned bound]
  simp [C.Scalar.put]

private theorem increased (place_ : ordinary vars p)
    (eq : C.Scalar.Action.assign (.outer p) e = bump p delta) (ran : value (lookup vars s) e = some v)
    (put : putWord vars s p v = some t) :
    (C.Scalar.Fragment.mk [] [.assign (.outer p) e] next).exec (addr vars) (store vars s) =
      some ⟨next,store vars t⟩ := by
  let expr := C.Scalar.Expr.binary .add (.load (.outer p)) (C.Scalar.Motion.literal delta)
  have form : e = expr := (C.Scalar.Action.assign.inj eq).2
  have reg : Primary vars expr := by simpa [Primary,expr,C.Scalar.Motion.literal,C.Scalar.Scoped.references,C.Views.Motion.Fits] using place_
  rw [form,value,←evaluation reg] at ran
  obtain ⟨ix,rfl⟩ := actual place_ put
  rw [eq,assigned ix]
  cases first : readWord s (addr vars p) with
  | none =>
    have no : get vars s (.outer p) = none := by
      change store vars s (addr vars p) = none
      simp [store,origin place_,first]
    simp [expr,C.Scalar.Expr.eval,no] at ran
  | some x =>
    have slot := resident (vars:=vars) first
    have add_ : expr.eval (get vars s) = some (Words.number (x+delta)) := Renderer.Motion.sum slot delta
    simp [add_,toWord_number] at ran
    rw [←ran]
    exact Renderer.Motion.bump_effect slot delta

theorem assignment (facts : Facts vars n s) (ran : value (lookup vars s) e = some v)
    (wrote : putWord vars s p v = some t) : Record vars n (.assign p e next) s t := by
  refine ⟨stablePut (fun _ hit => by simp [touched,Block.output,hit]) wrote,?_,?_⟩
  · rintro dst ⟨rfl,known⟩
    exact ⟨v,output known wrote⟩
  · rintro m ⟨known,eq,renew⟩
    exact Renderer.Motion.rebased renew facts (increased known eq ran wrote)

theorem saved {u : Use} (read : readWord s (addr vars u.key) = some v) (wrote : putWord vars s u.dst v = some t) :
    Record vars n (.calculation (.saved u)) s t := by
  refine ⟨stablePut (fun _ hit => by simp [touched,Calculation.touched,hit]) wrote,?_,?_⟩
  · rintro dst ⟨rfl,reg⟩
    exact ⟨v,output reg wrote⟩
  · rintro m ⟨reg,aux,rfl⟩
    have pos := output reg wrote
    have diff : addr vars u.dst ≠ addr vars u.key := Nat.ne_of_lt <| Nat.lt_of_lt_of_le (origin reg) (spill aux)
    obtain ⟨ix,rfl⟩ := actual reg wrote
    refine ⟨?_,v,?_,Renderer.Motion.load pos⟩
    · intro a ha
      have e : a = u.dst := by simpa [Memo.copy,C.Scalar.Motion.sources,C.Scalar.Scoped.references,C.Scalar.Motion.source] using ha
      exact ⟨v,e.symm ▸ pos⟩
    · exact resident (by simpa [Memo.copy,readWord,diff] using read)

end ViveProofs.Renderer.Views.Motion
