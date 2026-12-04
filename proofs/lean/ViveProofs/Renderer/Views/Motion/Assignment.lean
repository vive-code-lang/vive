-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Motion.Record
import ViveProofs.Renderer.Motion.Rebase
import ViveProofs.Renderer.Motion.Bindings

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

private theorem scalarWrite (facts : Facts vars n s) (known : Computable vars n p e)
    (ran : value (lookup vars s) e = some v) (put : putWord vars s p v = some t) :
    (C.Scalar.Fragment.mk [] [.assign (.outer p) e] next).exec (addr vars) (store vars s) =
      some ⟨next,store vars t⟩ := by
  obtain ⟨bound,mem,primary_,good,req⟩ := known
  obtain ⟨op,_⟩ := Option.isSome_iff_exists.mp good
  obtain ⟨_,slot⟩ := Renderer.Motion.cells facts p mem
  obtain ⟨x,eval⟩ := Renderer.Motion.total (ops:=.specified) op.down (fun i hit => Renderer.Motion.cells facts i (req hit))
  have read : e.eval (get vars s) = some (Words.number x) := eval
  have value_ : C.Views.value (lookup vars s) e = some x := by
    simp [C.Views.value,←evaluation primary_,read,toWord_number]
  have same := Option.some.inj (value_.symm.trans ran)
  subst v
  obtain ⟨ix,rfl⟩ := actual bound put
  rw [assigned ix]
  change (C.Scalar.Action.assign (.outer p) e).exec _ _ (C.Scalar.State.enter [] (store vars s)) = _
  rw [C.Scalar.Action.exec]
  change ((e.eval (get vars s)).bind _) = _
  rw [read,Option.some_bind]
  change (((C.Scalar.State.enter [] (store vars s)).write (addr vars) (.outer p) x.toNat).bind _) = _
  rw [Renderer.Motion.wrote slot,Option.some_bind]
  rfl

theorem assignment (facts : Facts vars n s) (ran : value (lookup vars s) e = some v)
    (wrote : putWord vars s p v = some t) : Record vars n (.assign p e next) s t := by
  refine ⟨stablePut (fun _ hit => by simp [touched,Block.output,hit]) wrote,?_,?_⟩
  · rintro dst ⟨rfl,known⟩
    exact ⟨v,output known wrote⟩
  · rintro m ⟨known,renew⟩
    exact Renderer.Motion.rebased renew facts (scalarWrite facts known ran wrote)

theorem exactPut (place_ : physical vars dst) (wrote : putWord vars s dst v = some t)
    (fits : ∀ i, C.Views.number? vars dst = some i → C.Views.Fits vars i v) :
    addr vars dst < s.size ∧ s.set! (addr vars dst) (some (.word v)) = t := by
  have pos := keyed place_
  by_cases bound : addr vars dst < s.size
  · exact ⟨bound,by simpa [putWord,pos,guard,bound,(fits _ pos).exact] using wrote⟩
  · simp [putWord,pos,guard,bound] at wrote
    cases wrote

theorem exactStore (place_ : physical vars dst) (wrote : putWord vars s dst v = some t)
    (fits : ∀ i, C.Views.number? vars dst = some i → C.Views.Fits vars i v) :
    store vars t (addr vars dst) = some (scalar v) := by
  obtain ⟨bound,rfl⟩ := exactPut place_ wrote fits
  rw [assigned bound]
  simp [C.Scalar.put]

theorem saved {u : Use} (read : readWord s (addr vars u.key) = some v) (wrote : putWord vars s u.dst v = some t)
    (fits : ∀ i, C.Views.number? vars u.dst = some i → C.Views.Fits vars i v) :
    Record vars n (.calculation (.saved u)) s t := by
  refine ⟨stablePut (fun _ hit => by simp [touched,Calculation.touched,hit]) wrote,?_,?_⟩
  · rintro dst ⟨rfl,reg⟩
    exact ⟨v,exactStore reg wrote fits⟩
  · rintro m ⟨reg,aux,rfl⟩
    have pos := exactStore reg wrote fits
    have diff : addr vars u.dst ≠ addr vars u.key := Nat.ne_of_lt <| Nat.lt_of_lt_of_le (localCell reg) (spill aux)
    obtain ⟨ix,rfl⟩ := exactPut reg wrote fits
    refine ⟨?_,v,?_,Renderer.Motion.load pos⟩
    · intro a ha
      have e : a = u.dst := by simpa [Memo.copy,C.Scalar.Motion.sources,C.Scalar.Scoped.references,C.Scalar.Motion.source] using ha
      exact ⟨v,e.symm ▸ pos⟩
    · exact resident (by simpa [Memo.copy,readWord,diff] using read)

end ViveProofs.Renderer.Views.Motion
