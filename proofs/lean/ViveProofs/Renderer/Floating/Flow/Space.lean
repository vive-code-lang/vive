-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Flow.Locations
import ViveProofs.Renderer.Floating.Entry

/-!
# Live values in the surviving C objects

The physical relation covers exactly the slot homes emitted as C
declarations. Each has a writable object of the declared carrier
type. Its contents represent the source slot whenever the latter
contains a numerical value. Stores to a slot with no physical home
affect only the logical state. A present slot has a distinct physical
address, so its writes preserve the relation at all other homes.
-/

namespace ViveProofs.Renderer.Floating.Flow

open Vive.Core Native Reference
open Vive.C.Scalar (Variable Address Store CType Cell)
open Vive.C.Floating (Worker)
open Native.FloatingC.Flow (Places homes locations Signature)
open Native.FloatingC.Workers (storage)
open Arithmetic.Floating (FloatAt WordAt)

variable {vars : Places} {q : CheckedProc} {w : Worker} {addr : Address} {store : Store} {slots : Slots}
variable {i j : Nat} {x y : Variable}

def Carries (ty : CType) (slot : Option (Option Value)) (object : Option Cell) :=
  ∃ bits, object = some ⟨ty,bits,true⟩ ∧ ∀ v n, slot = some (some v) → representation v = some n →
    ty = n.ty ∧ bits = some n.val

def Space (vars : Places) (addr : Address) (store : Store) (slots : Slots) :=
  ∀ i v, vars i = some v → Carries v.ty slots[i]? (store (addr v.place))

theorem home (hit : vars i = some x) : (homes vars).place i = some x.place := by simp [homes,hit]

theorem separate (idx : Indexed w) : ∀ i, Separate (homes (locations q w)) w.address i := by
  unfold locations
  split
  · exact idx.separate
  intro i j x y xi yj diff
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some.mp xi
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some.mp yj
  dsimp at ha hb
  split at ha <;> try contradiction
  split at hb <;> try contradiction
  exact Renderer.Workers.Indexed.distinct idx i j a b ha hb diff

namespace Space
variable (o : Space vars addr store slots)
include o

theorem allocated (hit : vars i = some x) :
    ∃ cell, store (addr x.place) = some cell ∧ cell.ty = x.ty ∧ cell.writable := by
  obtain ⟨bits,cell,_⟩ := o _ _ hit
  exact ⟨_,cell,rfl,rfl⟩

theorem load (hit : vars i = some x) (live : slots[i]? = some (some value)) (rep : representation value = some n) :
    x.ty = n.ty ∧ Eval (lookup addr store) (.load (.outer x.place)) n.ty n.val := by
  obtain ⟨bits,stored,holds⟩ := o _ _ hit
  obtain ⟨ty,rfl⟩ := holds value n live rep
  exact ⟨ty,by simp [Eval, Vive.C.Scalar.Expr.eval,lookup,Vive.C.Scalar.State.lookup,Vive.C.Scalar.State.enter,stored,ty]⟩

theorem ready (hit : vars i = some x) (type_ : FloatingC.resultType op = some x.ty) :
    Ready (homes vars) addr store i op := by
  obtain ⟨cell,stored,ty,writable⟩ := o.allocated hit
  exact ⟨_,type_,_,cell,home hit,stored,ty,writable⟩

theorem install (apart : Separate (homes vars) addr i) (hit : vars i = some x) (type_ : x.ty = n.ty)
    (rep : representation v = some n) :
    Space vars addr (Floating.install addr store x.place (some v)) (slots.set! i (some v)) := by
  intro k y held
  by_cases same : i = k
  · subst k
    cases Option.some.inj (hit.symm.trans held)
    refine ⟨some n.val,by simp [Floating.install,rep,Vive.C.Scalar.put,type_],?_⟩
    intro v' n' at_ repr
    have inside := (Array.getElem?_eq_some_iff.mp at_).1
    simp only [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds] at inside
    have h : v = v' := by simpa [Array.set!_eq_setIfInBounds,inside] using at_
    subst v'
    exact Option.some.inj (rep.symm.trans repr) ▸ ⟨type_,rfl⟩
  · rw [install_other (apart k _ _ (home hit) (home held) same)]
    simpa [Array.set!_eq_setIfInBounds,same,Ne.symm same] using o _ _ held

theorem skip (absent : vars i = none) (v : Value) : Space vars addr store (slots.set! i (some v)) := by
  intro k y held
  have diff : i ≠ k := by rintro rfl; rw [absent] at held; contradiction
  simpa [Array.set!_eq_setIfInBounds,diff,Ne.symm diff] using o _ _ held

theorem vacate (i : Nat) : Space vars addr store (slots.set! i none) := by
  intro k y held
  by_cases same : i = k
  · subst k
    obtain ⟨bits,cell,_⟩ := o _ _ held
    refine ⟨bits,cell,?_⟩
    intro v n got _
    obtain ⟨lt,val⟩ := Array.getElem?_eq_some_iff.mp got
    simp only [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds] at lt
    simp [Array.set!_eq_setIfInBounds,lt] at val
  · simpa [Array.set!_eq_setIfInBounds,same,Ne.symm same] using o _ _ held

theorem word (live : WordAt slots arg u) (exists_ : ∀ i, arg = .reg i → (vars i).isSome) :
    wordAt (homes vars) (lookup addr store) arg u := by
  cases arg with
  | lit =>
    cases live
    exact ⟨_,rfl,eval_literal (fits_carrier .binary64 u.toNat_lt)⟩
  | reg i =>
    obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp (exists_ i rfl)
    exact ⟨_,by simp [ScalarC.Homes.arg,homes,hit],(o.load hit live (n := ⟨.u64,u.toNat⟩) rfl).2⟩

theorem float (live : FloatAt slots p i raw) (exists_ : (vars i).isSome) :
    rawAt (homes vars) (lookup addr store) p i raw := by
  obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp exists_
  exact ⟨_,by simp [FloatingC.load,home hit],(o.load hit live (n := ⟨Vive.C.Floating.carrier p,raw.toNat⟩) rfl).2⟩

theorem inputs (input : Arithmetic.Floating.Inputs slots op pred) (named : FloatingC.Flow.Named vars op) :
    Inputs (homes vars) (lookup addr store) op pred := by
  cases input <;> constructor
  all_goals first
    | apply o.word (by assumption); rintro k rfl; exact named k List.mem_cons_self
    | apply o.float (by assumption); apply named; simp [ScalarOp.inputs]

end Space

end ViveProofs.Renderer.Floating.Flow
