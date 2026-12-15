-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Demand.Transfer
import ViveProofs.Renderer.Words.Width

/-! A single correspondence between declared Core words and the
    actual C homes supplies operands in every width specialization. -/
namespace ViveProofs.Renderer.Words.Demand
open Vive.Core

open Native Reference
open Vive.C.Scalar
open ScalarC (homes)
open WordDemand (Mask stored operand)
open Width (rep kept)
open Renderer.Workers (WordVal word_cast)

def WordSlot (p : CheckedProc) (i : Nat) :=
  i < p.decl.slots.toArray.size ∧ (p.decl.slots.toArray[i]?.getD default).ty = .word

def Input (p : CheckedProc) : Arg → Prop
  | .lit _ => True
  | .reg i => WordSlot p i

theorem input_types {p : CheckedProc}
    (h : Typing.HasOperands (Typing.env graph p.decl plan) (.bin f dst x y)) : Input p x ∧ Input p y := by
  have each (i : Nat) (mem : i ∈ (Typing.operands (.bin f dst x y)).2) : WordSlot p i := by
    obtain ⟨valid,ty⟩ := h.2.2 i mem
    exact ⟨valid,ty.resolve_left (by simp [Typing.scalarInt])⟩
  constructor
  · cases x with
    | lit => trivial
    | reg i =>
      apply each i
      cases y
      · exact .head _
      · exact .tail _ (.head _)
  · cases y with
    | lit => trivial
    | reg i => apply each i; cases x <;> exact .head _

/-- Logical word slots are associated with their physical C objects.
    Private u32 homes contain only the selected projection, while u64
    homes contain all bits. Other declared types are outside the relation. -/
def Frame (e : Emitter) (addr : Address) (store : Store) (slots : Slots) :=
  ∀ i p v, WordSlot e.proc i → (homes e).place i = some p → readArg slots (.reg i) = .ok v →
    ∃ writable, store (addr p) = some ⟨.fixed (rep (e.lowWords.contains i)),some (kept (e.lowWords.contains i) v),writable⟩

variable {e : Emitter} {addr : Address} {store : Store} {slots : Slots} {mask : Mask}
variable {i : Nat} {x : Arg} {v : UInt64} {p : Place} {rhs : Expr}

abbrev Match (e : Emitter) := Linked e.proc e.storedWords e.lowWords

theorem bits (link : Match e mask) (i : Nat) (z : UInt64) : (stored mask i z).toNat = kept (e.lowWords.contains i) z := by
  rw [link.2 i]
  unfold stored kept
  split <;> simp

theorem Frame.load (frame_ : Frame e addr store slots) (link : Match e mask)
    (known : WordSlot e.proc i) (loc : (homes e).place i = some p) (read : readArg slots (.reg i) = .ok v)
    (locals : List CType) :
    Eval ((State.enter locals store).lookup addr) (.load (.outer p)) (.fixed (rep (e.lowWords.contains i))) (stored mask i v).toNat := by
  obtain ⟨_,cell⟩ := frame_ i p v known loc read
  rw [bits link]
  simp [Eval,Expr.eval,State.lookup,State.enter,cell]

theorem Frame.carrier (frame_ : Frame e addr store slots) (link : Match e mask)
    (known : Input e.proc x) (src : (homes e).arg x = some rhs) (read : readArg slots x = .ok v)
    (locals : List CType) : WordVal ((State.enter locals store).lookup addr) rhs (operand mask x v) := by
  cases x with
  | lit u =>
    cases Option.some.inj src
    cases Except.ok.inj read
    exact eval_literal (word_range _)
  | reg i =>
    obtain ⟨_,p,_,loc⟩ := Renderer.Operands.place_present e i
    have actual := frame_.load link known loc read locals
    have form : (homes e).widen i = e.lowWords.contains i := rfl
    cases h : e.lowWords.contains i <;> simp [ScalarC.Homes.arg,loc,form,h] at src <;> subst rhs
    · rw [h] at actual
      exact actual
    · have result := eval_cast actual .u64
      rw [word_cast] at result
      exact result

theorem Frame.raw (frame_ : Frame e addr store slots) (link : Match e mask)
    (known : Input e.proc x) (src : (Width.Form.truncated.homes e).arg x = some rhs)
    (read : readArg slots x = .ok v) (locals : List CType) :
    Narrow.Amount ((State.enter locals store).lookup addr) rhs (operand mask x v) := by
  cases x with
  | lit u =>
    cases Option.some.inj src
    cases Except.ok.inj read
    exact ⟨.u64,eval_literal (word_range _)⟩
  | reg i =>
    obtain ⟨_,p,_,loc⟩ := Renderer.Operands.place_present e i
    simp [Width.Form.homes,ScalarC.Homes.arg,loc] at src
    subst rhs
    exact ⟨_,frame_.load link known loc read locals⟩

theorem Frame.input (frame_ : Frame e addr store slots) (link : Match e mask) (form : Width.Form)
    (known : Input e.proc x) (src : (form.homes e).arg x = some rhs) (read : readArg slots x = .ok v)
    (locals : List CType) : form.input ((State.enter locals store).lookup addr) rhs (operand mask x v) := by
  cases form with
  | scalar => exact frame_.carrier link known src read locals
  | product => exact frame_.carrier link known src read locals
  | bounded => exact ⟨.u64,frame_.carrier link known src read locals⟩
  | literal _ => exact frame_.raw link known src read locals
  | truncated =>
    obtain ⟨t,got⟩ := frame_.raw link known src read locals
    have lo := eval_cast got .u32
    rw [LowBits.convert] at lo
    exact lo

/-- Storing into a slot preserves the other live physical word homes.
    The destination itself may be an operand of the instruction. -/
def Separate (e : Emitter) (addr : Address) (slots : Slots) (dst : Nat) (out : Place) :=
  ∀ i p v, WordSlot e.proc i → (homes e).place i = some p → readArg slots (.reg i) = .ok v → i ≠ dst → addr out ≠ addr p

theorem Frame.write (frame_ : Frame e addr store slots) (home : (homes e).place dst = some out)
    (apart : Separate e addr slots dst out) (u : UInt64) :
    let low := e.lowWords.contains dst
    Frame e addr (written store addr out (rep low) (kept low u)) (slots.set! dst (some (.word u))) := by
  intro low i loc v word place read
  by_cases same : i = dst
  · subst i
    cases Option.some.inj (place.symm.trans home)
    by_cases bound : dst < slots.size
    · simp [readArg,liveAt,Array.set!_eq_setIfInBounds,bound,bind,Except.bind,pure,Except.pure] at read
      cases read
      exact ⟨true,by simp [written,put,low]⟩
    · simp [readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,bound,bind,Except.bind] at read
  · simp only [readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne (Ne.symm same)] at read
    obtain ⟨w,cell⟩ := frame_ i loc v word place read
    exact ⟨w,by simpa [written,put,apart i loc v word place read same] using cell⟩

end ViveProofs.Renderer.Words.Demand
