-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Workers
import ViveProofs.Renderer.Slots

/-! Physical storage for scalar C workers. The parameter and local
    declarations determine each object's type and lvalue. -/

namespace ViveProofs.Renderer.Workers
open Vive.Core Native Reference Arithmetic
open Vive.C.Scalar
open ScalarC.Workers (layout HasType ArgType)
variable {w : Worker} {addr : Address} {store : Store} {slots : Slots} {r : IntRep} {v : Variable}
variable {i : Nat} {value : Value}

def raw : Value → Option UInt64
  | .word x => some x
  | .octet x => some x.toUInt64
  | _ => none

/-- The octet carrier is only used for an unsigned eight-bit object.
    A refined octet may instead occupy the regular word carrier. -/
def Payload (ty : CType) (value : Value) (n : Int) :=
  raw value = some (intWord n) ∧ (ty ≠ .fixed IntDomain.octet.rep → value = .word (intWord n))

theorem stored (fit : InRange d.rep n) : Payload (.fixed d.rep) (integerValue d (intWord n)) n := by
  have h := read_stored (slots := #[some (integerValue d (intWord n))]) (i := 0) fit rfl
  by_cases oct : d = .octet
  · simpa [Payload,readInteger,liveAt,integerValue,oct,raw,pure,Except.pure,bind,Except.bind] using h
  · simp [Payload,oct,integerValue,raw]

theorem live_cell (h : liveAt slots i = .ok value) : slots[i]? = some (some value) := by
  unfold liveAt at h
  split at h
  · rename_i found
    cases h
    exact Option.join_eq_some.mp found
  · contradiction

theorem raw_read (h : readInteger slots (.reg i) = .ok word) :
    ∃ v, slots[i]? = some (some v) ∧ raw v = some word := by
  obtain ⟨v,live,payload⟩ := Result.bind_ok h
  refine ⟨v,live_cell live,?_⟩
  cases v <;> simp [pure,Except.pure,throw] at payload
  all_goals simp [raw,payload]

def Distinct (w : Worker) (addr : Address) :=
  ∀ (i j : Nat) (x y : Variable), w.vars[i]? = some x → w.vars[j]? = some y →
    i ≠ j → addr x.place ≠ addr y.place

/-- Each outer object is allocated and writable. If the corresponding
    slot is live, the object's initialized contents encode its payload.
    A vacant slot places no constraint on the contents. -/
structure Aligned (w : Worker) (addr : Address) (store : Store) (slots : Slots) : Prop where
  size : slots.size = w.vars.length
  object : ∀ (i : Nat) v, w.vars[i]? = some v →
    ∃ old, store (addr v.place) = some ⟨v.ty,old,true⟩ ∧
      ∀ u, slots[i]? = some (some u) → ∃ n, old = some n ∧ v.ty.Fits n ∧ Payload v.ty u n

theorem Aligned.read (h : Aligned w addr store slots) (var : w.vars[i]? = some v)
    (source : slots[i]? = some (some value)) :
    ∃ n, store (addr v.place) = some ⟨v.ty,some n,true⟩ ∧ v.ty.Fits n ∧ Payload v.ty value n := by
  obtain ⟨_,phys,log⟩ := h.object i v var
  obtain ⟨n,rfl,fit,raw⟩ := log value source
  exact ⟨n,phys,fit,raw⟩

theorem Aligned.allocated (h : Aligned w addr store slots) (var : w.vars[i]? = some v) :
    ∃ old, store (addr v.place) = some ⟨v.ty,old,true⟩ := by
  obtain ⟨old,phys,_⟩ := h.object i v var
  exact ⟨old,phys⟩

theorem Aligned.encodes (h : Aligned w addr store slots) : Encodes (layout w) addr store slots := by
  intro i word read
  obtain ⟨value,get,raw⟩ := raw_read read
  have inside : i < w.vars.length := h.size ▸ (Array.getElem?_eq_some_iff.mp get).1
  let v := w.vars[i]
  have var : w.vars[i]? = some v := getElem?_pos ..
  obtain ⟨n,cell,_,eq⟩ := h.read var get
  exact ⟨v.place,v.ty,n,true,by simp [layout,var],cell,Option.some.inj (eq.1.symm.trans raw)⟩

theorem Aligned.arg (h : Aligned w addr store slots) (typed : ArgType w r x)
    (read : readInteger slots x = .ok word) : ∃ n, InRange r n ∧ intWord n = word := by
  cases x with
  | lit b =>
    cases read
    exact ⟨r.decode word,by rw [decode_eq]; exact represent_range ..,typed⟩
  | reg i =>
    obtain ⟨val,get,raw⟩ := raw_read read
    obtain ⟨v,var,t⟩ := Option.map_eq_some'.mp typed
    obtain ⟨n,_,fit,eq⟩ := h.read var get
    rw [t] at fit
    exact ⟨n,fit,Option.some.inj (eq.1.symm.trans raw)⟩

def writeVar (store : Store) (addr : Address) (v : Variable) (n : Int) :=
  put store (addr v.place) ⟨v.ty,some n,true⟩

theorem Aligned.put (h : Aligned w addr store slots) (sep : Distinct w addr) (var : w.vars[i]? = some v)
    (fit : v.ty.Fits n) (eq : Payload v.ty value n) :
    Aligned w addr (writeVar store addr v n) (slots.set! i (some value)) := by
  refine ⟨by simpa using h.size,?_⟩
  intro j other hit
  by_cases same : i = j
  · subst j
    cases Option.some.inj (var.symm.trans hit)
    refine ⟨some n,by simp [writeVar,Vive.C.Scalar.put],fun u seen => ?_⟩
    have inside : i < slots.size := h.size.symm ▸ (List.getElem?_eq_some_iff.mp var).1
    simp [Array.set!_eq_setIfInBounds,inside] at seen
    cases seen
    exact ⟨n,rfl,fit,eq⟩
  · have apart := sep _ _ _ _ var hit same
    simpa [writeVar,Vive.C.Scalar.put,apart,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne same]
      using h.object j other hit

theorem Aligned.clear (h : Aligned w addr store slots) (i : Nat) :
    Aligned w addr store (slots.set! i none) := by
  refine ⟨by simpa using h.size,?_⟩
  intro j v var
  obtain ⟨old,phys,log⟩ := h.object j v var
  refine ⟨old,phys,fun u seen => ?_⟩
  by_cases same : i = j
  · subst j
    have inside : i < slots.size := h.size.symm ▸ (List.getElem?_eq_some_iff.mp var).1
    simp [Array.set!_eq_setIfInBounds,inside] at seen
  · apply log u
    simpa [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne same] using seen

end ViveProofs.Renderer.Workers

namespace ViveProofs.Renderer.Workers
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar

/-- Finite executions in the scalar fragment stay in one procedure.
    The outer Reference memory is carried through every step. -/
inductive Related (q : CheckedProc) (w : Worker) (pcs : List Nat) (addr : Address) (mem : Memory) :
    Next → Status → Prop where
  | next (atPC : pc ∈ pcs) (aligned : Aligned w addr store slots) :
    Related q w pcs addr mem (.next ⟨q,pc,slots⟩ [] mem) (.running ⟨Vive.C.label pc,store⟩)
  | done (aligned : Aligned w addr store slots) :
    Related q w pcs addr mem (.stop (.returned ok slots) mem) (.returned ok store)

end ViveProofs.Renderer.Workers
