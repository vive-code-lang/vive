-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Image

/-! C writes one word to each designated pointer. A distinct-address
proof follows from the preflight. Apart from those addresses, the
caller's store retains every old cell. Struct publication initializes
the same ordered fields in the returned object. -/

namespace ViveProofs.ABI.Tuple
open Vive.C.Scalar

abbrev resultCell (v : Int) : Cell := ⟨.u64,some v,true⟩

def Writable (dst : Destinations) (caller : Store) (k : Nat) :=
  ∀ i < k, ∃ old, caller (dst i).toNat = some ⟨.u64,old,true⟩

def Distinct (dst : Destinations) (k : Nat) :=
  ∀ {i j}, i < k → j < k → (dst i).toNat = (dst j).toNat → i = j

/-- The updated caller contains exactly the requested writes. -/
structure Stores (dst : Destinations) (base : Nat) (values : List Int) (caller updated : Store) : Prop where
  placed : ∀ (i : Nat) v, values[i]? = some v → updated (dst (base+i)).toNat = some (resultCell v)
  other : ∀ addr, (∀ j < values.length, (dst (base+j)).toNat ≠ addr) → updated addr = caller addr

private theorem Writable.update (h : Writable dst caller k) :
    Writable dst (put caller addr (resultCell v)) k := by
  intro i hi
  by_cases eq : (dst i).toNat = addr
  · exact ⟨some v,by simp [put,eq]⟩
  · simpa [put,eq,Ne.symm eq] using h i hi

theorem copy (values : List Int) (live : Writable dst caller k) (distinct : Distinct dst k)
    (bounds : base + values.length ≤ k) :
    ∃ updated, TupleAdapter.copy dst caller base values = some updated ∧ Stores dst base values caller updated := by
  induction values generalizing caller base with
  | nil => exact ⟨caller,rfl,by simp,fun _ _ => rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons] at bounds
    have ok : base < k := by omega
    obtain ⟨_,hit⟩ := live base ok
    let next := put caller (dst base).toNat (resultCell x)
    have rest : Writable dst next k := live.update
    obtain ⟨updated,copied,h⟩ := ih rest (base := base+1) (by omega)
    refine ⟨updated,by simpa [TupleAdapter.copy,hit,guard,next] using copied,?_,?_⟩
    · intro i v found
      cases i with
      | zero =>
        cases Option.some.inj found
        simp only [Nat.add_zero]
        rw [h.other (dst base).toNat]
        · simp [next,put]
        intro j hj same
        have lt : base+1+j < k := by omega
        have := distinct lt ok same
        omega
      | succ i =>
        have p := h.placed i v found
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using p
    · intro addr out
      have head : (dst base).toNat ≠ addr := out 0 (by simp)
      have tail (j : Nat) (hj : j < xs.length) : (dst (base+1+j)).toNat ≠ addr := by
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using out (j+1) (by simp [hj])
      rw [h.other addr tail]
      simp [next,put,head,Ne.symm head]

private theorem reading (f : Nat → Int) (work : Store) (base count : Nat)
    (loaded : ∀ i, base ≤ i → i < base+count → TupleAdapter.read work i = some (f i)) :
    (List.range' base count).mapM (TupleAdapter.read work) = some ((List.range' base count).map f) := by
  induction count generalizing base with
  | zero => rfl
  | succ k ih =>
    have first := loaded base (by omega) (by omega)
    have tail := ih (base+1) (fun i lo hi => loaded i (by omega) (by omega))
    simp only [List.range'_succ,List.mapM_cons,List.map_cons,first,tail]
    rfl

/-- Every fresh field is read from its assigned worker slot, in order. -/
theorem read_fields (a : TupleAdapter) (out : Nat → Int)
    (all : ∀ j < a.count, TupleAdapter.read work (a.inputs.length+j) = some (out j)) :
    a.fields work = some ((List.range a.count).map out) := by
  let n := a.inputs.length
  unfold TupleAdapter.fields
  rw [reading (fun i => out (i-n))]
  · apply congrArg some
    apply List.ext_getElem (by simp)
    intro j _ _
    simp [List.getElem_range,n,Nat.add_sub_cancel_left]
  · intro i lo hi
    have hit := all (i-n) (by unfold n; omega)
    rwa [show a.inputs.length+(i-n) = i by unfold n; omega] at hit

/-- Actual pointers denote live writable word objects. The wrapper
establishes distinctness by its preflight. -/
def Objects (a : TupleAdapter) (dst : Destinations) (caller : Store) :=
  ¬a.byValue → Writable dst caller a.count

inductive Delivered (byValue : Bool) (dst : Destinations) (values : List Int) (caller : Store) :
    TupleResult → Prop where
  | fields (style : byValue) : Delivered byValue dst values caller (.returned true (some values) caller)
  | copied (style : ¬byValue) (writes : Stores dst 0 values caller updated) :
      Delivered byValue dst values caller (.returned true none updated)

theorem publish {style : Bool} (values : List Int) (bound : values.length = k)
    (objects : ¬style → Writable dst caller k) (separate : ¬style → Distinct dst k) :
    Delivered style dst values caller (TupleAdapter.publish style dst caller values) := by
  unfold TupleAdapter.publish
  by_cases flag : style
  · simp only [if_pos flag]
    exact .fields flag
  obtain ⟨u,transferred,posted⟩ := copy values (objects flag) (separate flag) (base := 0) (by simp [bound])
  simp only [if_neg flag,transferred]
  exact .copied flag posted

theorem delivered (a : TupleAdapter) (objects : Objects a dst caller) (ok : DestinationsOK a dst)
    (f : Nat → Int) (all : ∀ j < a.count, TupleAdapter.read work (a.inputs.length+j) = some (f j)) :
    Delivered a.byValue dst ((List.range a.count).map f) caller (a.finish dst caller (.returned true work)) := by
  rw [TupleAdapter.finish,read_fields a f all]
  exact publish (k := a.count) _ (by simp) objects (fun flag _ _ hi hj same => ok.unique flag hi hj same)

end ViveProofs.ABI.Tuple
