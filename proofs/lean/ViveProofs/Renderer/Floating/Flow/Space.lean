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
open Vive.C.Scalar (Variable Address Store CType Cell Number converted)
open Vive.C.Floating (Worker)
open Native.FloatingC.Flow (Places homes locations Signature)
open Arithmetic.Floating (FloatAt WordAt)

variable {vars : Places} {q : CheckedProc} {w : Worker} {addr : Address} {store : Store} {slots : Slots}
variable {i j : Nat} {x y : Variable}

theorem physical_bits (ty) (v) (n : Number) :
    intWord (physical ty v n).val = intWord n.val := by
  unfold physical
  split
  · exact ‹_ ∧ _ ∧ _›.2.2
  · rfl

theorem physical_fits (h : representation v = some n) :
    (physical t v n).ty.Fits (physical t v n).val := by
  unfold physical
  split
  · exact convert_range ..
  · exact representation_fits h

theorem physical_input (u : UInt64) (fit : intWord (t.convert u.toNat) = u) :
    physical t (.word u) ⟨.u64,u.toNat⟩ = converted t u.toNat := by
  by_cases ty : t = .u64
  · subst t; simp [physical,isWord, converted, Workers.word_cast]
  · simp [physical,isWord,ty,fit,intWord_nat]

theorem physical_bool (u : UInt64) (fit : CType.boolean.Fits (u.toNat : Int)) :
    physical .boolean (.word u) ⟨.u64,u.toNat⟩ = ⟨.boolean,u.toNat⟩ := by
  simp [physical,isWord,converted,convert_id fit]

theorem physical_value (fit : n.ty.Fits n.val) (kind : t = (physical t v n).ty) :
    (physical t v n).val = t.convert n.val := by
  unfold physical at *
  split at kind
  · rename_i good
    rw [if_pos good]
    rfl
  · rename_i bad
    rw [if_neg bad,kind,convert_id fit]

def Carries (ty : CType) (slot : Option (Option Value)) (object : Option Cell) :=
  ∃ bits, object = some ⟨ty,bits,true⟩ ∧ ∀ v n, slot = some (some v) → representation v = some n →
    ty = (physical ty v n).ty ∧ bits = some (physical ty v n).val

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
    x.ty = (physical x.ty value n).ty ∧ Eval (lookup addr store) (.load (.outer x.place)) x.ty (physical x.ty value n).val := by
  obtain ⟨bits,stored,holds⟩ := o _ _ hit
  obtain ⟨ty,rfl⟩ := holds value n live rep
  exact ⟨ty,by simp [Eval, Vive.C.Scalar.Expr.eval,lookup,Vive.C.Scalar.State.lookup,Vive.C.Scalar.State.enter,stored]⟩

theorem ready (hit : vars i = some x) (type_ : FloatingC.resultType op = some x.ty) :
    Ready (homes vars) addr store i op := by
  obtain ⟨cell,stored,ty,writable⟩ := o.allocated hit
  exact ⟨_,type_,_,cell,home hit,stored,ty,writable⟩

theorem put (apart : Separate (homes vars) addr i) (hit : vars i = some x)
    (type_ : x.ty = (physical x.ty v n).ty) (rep : representation v = some n) :
    Space vars addr (Vive.C.Scalar.put store (addr x.place) ⟨x.ty,some (physical x.ty v n).val,true⟩)
      (slots.set! i (some v)) := by
  intro k y held
  by_cases same : i = k
  · subst k
    cases Option.some.inj (hit.symm.trans held)
    refine ⟨some (physical x.ty v n).val,by simp [Vive.C.Scalar.put],?_⟩
    intro v' n' at_ repr
    have inside := (Array.getElem?_eq_some_iff.mp at_).1
    simp only [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds] at inside
    have h : v = v' := by simpa [Array.set!_eq_setIfInBounds,inside] using at_
    subst v'
    cases Option.some.inj (rep.symm.trans repr)
    exact ⟨type_,rfl⟩
  · have diff := apart k _ _ (home hit) (home held) same
    simpa [Vive.C.Scalar.put,diff,Ne.symm diff,Array.set!_eq_setIfInBounds,same,Ne.symm same] using o _ _ held

theorem install (apart : Separate (homes vars) addr i) (hit : vars i = some x) (type_ : x.ty = n.ty)
    (rep : representation v = some n) :
    Space vars addr (Floating.install addr store x.place (some v)) (slots.set! i (some v)) := by
  have full : physical x.ty v n = n := by rw [type_,physical_self]
  simpa [Floating.install,rep,full,←type_] using o.put apart hit (by rw [full]; exact type_) rep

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
    obtain ⟨ty,read⟩ := o.load hit live (n := ⟨.u64,u.toNat⟩) rfl
    by_cases plain : x.ty = .u64
    · simp [plain,physical] at read
      exact ⟨_,by simp [ScalarC.Homes.arg,homes,hit,plain],read⟩
    refine ⟨.cast .u64 (.load (.outer x.place)),by simp [ScalarC.Homes.arg,homes,hit,plain],?_⟩
    exact cast_bits read (physical_bits ..) (word_range u)

theorem integer (live : Arithmetic.Floating.IntegerAt slots arg u)
    (exists_ : ∀ i, arg = .reg i → (vars i).isSome) :
    integerAt (homes vars) (lookup addr store) arg u := by
  cases arg with
  | lit => exact integer_literal live
  | reg i =>
    obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp (exists_ i rfl)
    obtain ⟨v,n,got,encoded,bits⟩ := integer_bits live
    exact ⟨_,_,_,by simp [FloatingC.integerArg,FloatingC.load,homes,hit],
      (o.load hit got encoded).2,(physical_bits ..).trans bits⟩

theorem float (live : FloatAt slots p i raw) (exists_ : (vars i).isSome) :
    rawAt (homes vars) (lookup addr store) p i raw := by
  obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp exists_
  obtain ⟨ty,read⟩ := o.load hit live (n := ⟨Vive.C.Floating.carrier p,raw.toNat⟩) rfl
  simp [physical,isWord] at ty read
  rw [ty] at read
  exact ⟨_,by simp [FloatingC.load,home hit],read⟩

theorem inputs (input : Arithmetic.Floating.Inputs slots op pred) (named : FloatingC.Flow.Named vars op) :
    Inputs (homes vars) (lookup addr store) op pred := by
  cases input <;> constructor
  all_goals first
    | apply o.integer (by assumption); rintro k rfl; exact named k List.mem_cons_self
    | apply o.word (by assumption); rintro k rfl; exact named k List.mem_cons_self
    | apply o.float (by assumption); apply named; simp [ScalarOp.inputs]

end Space

end ViveProofs.Renderer.Floating.Flow
