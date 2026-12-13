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

/-- Reference Booleans are words. A C boolean object can represent
    such a word exactly when its value is zero or one. -/
def nativeType (ty : CType) (v : Value) (n : Number) : CType :=
  if (v matches .word _) ∧ ty = .boolean ∧ ty.Fits n.val then ty else n.ty

theorem fits_native (h : n.ty.Fits n.val) : (nativeType t v n).Fits n.val := by
  unfold nativeType
  by_cases fit : (v matches .word _) ∧ t = .boolean ∧ t.Fits n.val
  · rw [if_pos fit]; exact fit.2.2
  · rw [if_neg fit]; exact h

def Carries (ty : CType) (slot : Option (Option Value)) (object : Option Cell) :=
  ∃ bits, object = some ⟨ty,bits,true⟩ ∧ ∀ v n, slot = some (some v) → representation v = some n →
    ty = nativeType ty v n ∧ bits = some n.val

/-- A private signed word has the same 64 bits as the logical word. -/
def physical (ty : CType) (v : Value) (n : Number) : Number :=
  if (v matches .word _) ∧ ty = .i64 then converted .i64 n.val
  else ⟨nativeType ty v n,n.val⟩

theorem physical_exact (eq : representation v = some n) : physical n.ty v n = n := by
  cases v <;> try contradiction
  all_goals cases eq; rfl

theorem physical_fits (eq : representation v = some n) :
    (physical t v n).ty.Fits (physical t v n).val := by
  cases v <;> try contradiction
  case word u =>
    simp only [physical,true_and]; split
    · exact convert_range ..
    · exact fits_native (t:=t) (v:=.word u) (representation_fits eq)
  · simpa [physical,nativeType] using representation_fits eq

theorem bits64 (sign : Bool) (x : UInt64) :
    intWord ((CType.fixed ⟨sign,.u64⟩).convert x.toNat) = x := by
  apply UInt64.toNat_inj.mp
  have low := Plain.residue (IntRep.mk sign .u64) x.toNat (show 64 ≤ 64 by decide)
  rw [Arithmetic.encode_nat,Plain.representation,low,←Arithmetic.encode_nat,intWord_nat]

def Local (ty : CType) (slot : Option (Option Value)) (object : Option Cell) :=
  ∃ bits, object = some ⟨ty,bits,true⟩ ∧ ∀ v n, slot = some (some v) → representation v = some n →
    ty = (physical ty v n).ty ∧ bits = some (physical ty v n).val

theorem Carries.local_ (c : Carries ty slot object) : Local ty slot object := by
  obtain ⟨z,cell,ok⟩ := c
  refine ⟨z,cell,fun v n hold repr => ?_⟩
  obtain ⟨kind,rfl⟩ := ok v n hold repr
  by_cases flag : ty = .boolean
  · subst ty
    simpa [physical] using kind
  simp [nativeType,flag] at kind
  subst ty
  rw [physical_exact repr]
  exact ⟨rfl,rfl⟩

theorem Local.exact_ (c : Local ty slot object) (unsigned : ty ≠ .i64) : Carries ty slot object := by
  simpa only [Carries,Local,physical,unsigned,and_false,↓reduceIte] using c

def ExactSpace (vars : Places) (addr : Address) (store : Store) (slots : Slots) :=
  ∀ i v, vars i = some v → Carries v.ty slots[i]? (store (addr v.place))

def Space (vars : Places) (addr : Address) (store : Store) (slots : Slots) :=
  ∀ i v, vars i = some v → Local v.ty slots[i]? (store (addr v.place))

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
  have full : physical x.ty v n = n := by rw [type_,physical_exact rep]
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
    by_cases signed : x.ty = .i64
    · simp [physical,signed,converted] at read
      refine ⟨.cast .u64 (.load (.outer x.place)),by simp [ScalarC.Homes.arg,homes,hit,signed],?_⟩
      exact cast_bits read ((bits64 true u).trans (intWord_nat u).symm) (word_range u)
    by_cases flag : x.ty = .boolean
    · simp [physical,flag] at read
      exact ⟨_,by simp [ScalarC.Homes.arg,homes,hit,flag],eval_cast_eq read (word_range u)⟩
    simp [physical,nativeType,signed,flag] at ty read
    rw [ty] at read
    exact ⟨_,by simp [ScalarC.Homes.arg,homes,hit,signed,flag],read⟩

theorem float (live : FloatAt slots p i raw) (exists_ : (vars i).isSome) :
    rawAt (homes vars) (lookup addr store) p i raw := by
  obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp exists_
  obtain ⟨ty,read⟩ := o.load hit live (n := ⟨Vive.C.Floating.carrier p,raw.toNat⟩) rfl
  simp [physical,nativeType] at ty read
  rw [ty] at read
  exact ⟨_,by simp [FloatingC.load,home hit],read⟩

theorem inputs (input : Arithmetic.Floating.Inputs slots op pred) (named : FloatingC.Flow.Named vars op) :
    Inputs (homes vars) (lookup addr store) op pred := by
  cases input <;> constructor
  all_goals first
    | apply o.word (by assumption); rintro k rfl; exact named k List.mem_cons_self
    | apply o.float (by assumption); apply named; simp [ScalarOp.inputs]

end Space

end ViveProofs.Renderer.Floating.Flow
