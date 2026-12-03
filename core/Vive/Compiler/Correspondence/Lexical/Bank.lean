-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Assumptions
import Vive.Compiler.Correspondence.Lexical.Subregion

/-! A bank associates a physical place with its current symbolic value.
    Unmentioned places have no required contents. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.IR Core.Reference

structure Valuation where
  words : Inputs
  roots : Roots

instance : Coe Valuation Inputs := ⟨Valuation.words⟩

inductive Cell where
  | unknown
  | vacant
  | word (value : Term)
  | borrow (name : String) (medium : Medium)
  | slice (name : String) (first count : Term)
  | piece (name : String) (lo hi : Term)

def Cell.holds (v : Valuation) (slot : Option (Option Value)) : Cell → Prop
  | .unknown => True
  | .vacant => slot = some none
  | .word t => slot = some (some (.word (t.eval v)))
  | .borrow n k => retained v.roots n k slot
  | .slice n x y => ∃ p child, v.roots n = some (.words p) ∧
    Span.project p (x.eval v).toNat (y.eval v).toNat = some child ∧ slot = some (some (.span child))
  | .piece n x y => ∃ p d, v.roots n = some (.bytes p) ∧
    Subregion.Piece p d (x.eval v).toNat (y.eval v).toNat ∧ slot = some (some (.byteView d))

structure Bank where
  cells : Array Cell

def Bank.cell (b : Bank) (i : Nat) := b.cells[i]?.getD Cell.unknown

instance : CoeFun Bank (fun _ => Nat → Cell) := ⟨Bank.cell⟩

def Bank.ofFn (n : Nat) (f : Nat → Cell) : Bank := ⟨(Array.range n).map f⟩

theorem Bank.ofFn_at (n : Nat) (f : Nat → Cell) (i) :
    (Bank.ofFn n f) i = if i < n then f i else .unknown := by
  by_cases h : i < n <;> simp [cell,ofFn,h]
  rw [Array.getElem?_eq_none (by simp; omega)]; rfl

def Bank.holds (b : Bank) (v : Valuation) (slots : Slots) := ∀ i, (b i).holds v slots[i]?

theorem Bank.ofFn_holds {f : Nat → Cell} (ok : ∀ i, (f i).holds v slots[i]?) :
    (Bank.ofFn n f).holds v slots := by
  intro i
  rw [ofFn_at]; split
  · exact ok i
  · exact True.intro

def Bank.put (b : Bank) (dst : Nat) (val : Cell) : Bank :=
  if h : dst < b.cells.size then ⟨b.cells.set dst val h⟩
  else ofFn (dst+1) (fun i => if i = dst then val else b i)

theorem Bank.put_at (b : Bank) (dst : Nat) (val : Cell) (i) :
    b.put dst val i = if i = dst then val else b i := by
  unfold put
  split
  · by_cases h : i = dst
    · subst i; simp [cell]
    · simp [cell,h,Ne.symm h]
  · rw [ofFn_at]
    by_cases h : i < dst+1
    · exact if_pos h
    · have outside : ¬i < b.cells.size := by omega
      simp [h,cell,show i ≠ dst by omega]
      rw [Array.getElem?_eq_none (by omega)]; rfl

theorem Bank.updated {cell : Cell} {b : Bank} (h : b.holds v slots) (inside : dst < slots.size)
    (writes : Cell.holds v (some val) cell) :
    (b.put dst cell).holds v (slots.set! dst val) := by
  intro i
  by_cases e : i = dst
  · subst i
    simpa [Bank.put_at,inside,Array.set!_eq_setIfInBounds] using writes
  · simpa only [Bank.put_at,if_neg e,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne (Ne.symm e)] using h i

def Bank.get (b : Bank) (i : Nat) : Option Term :=
  match b i with
  | .word t => some t
  | _ => none

theorem Bank.value {b : Bank} (h : b.holds v slots) (read : b.get i = some t) :
    slots[i]? = some (some (.word (t.eval v))) := by
  have val := h i
  unfold get at read
  split at read <;> simp_all [Cell.holds]

def Bank.arg (b : Bank) : Arg → Option Term
  | .reg i => b.get i
  | .lit w => some (.lit w)

theorem Bank.read {b : Bank} (h : b.holds v slots) (a : b.arg x = some t) :
    readArg slots x = .ok (t.eval v) := by
  cases x with
  | reg i =>
    have found := Bank.value h a
    simp [readArg,liveAt,found,bind,Except.bind,pure,Except.pure]
  | lit k =>
    cases a
    rfl

def Bank.operand (b : Bank) (a : Arg) : Result {t // b.arg a = some t} :=
  match b.arg a with
  | some t => .ok ⟨t,rfl⟩
  | none => .error s!"unknown operand {repr a}"

abbrev Measures := List (String × Term)

def Measures.valid (ms : Measures) (v : Valuation) :=
  ∀ p ∈ ms, ∃ d, v.roots p.1 = some d ∧ p.2.eval v = d.size.toUInt64

structure State where
  facts : Facts
  bank : Bank
  sizes : Measures

structure State.Valid (s : State) (v : Valuation) (slots : Slots) (width : Nat) : Prop where
  facts : s.facts.holds v
  bank : s.bank.holds v slots
  size : slots.size = width
  measured : s.sizes.valid v

def State.put (s : State) (dst : Nat) (t : Term) := {s with bank := s.bank.put dst (.word t)}

theorem State.Valid.put (h : State.Valid s v slots width) (ok : i < width) (t : Term) :
    (s.put i t).Valid v (slots.set! i (some (.word (t.eval v)))) width :=
  ⟨h.facts, Bank.updated h.bank (by rwa [h.size]) rfl, by simpa using h.size,h.measured⟩

def State.assume (s : State) (t : Test) := {s with facts := s.facts.insert t}

theorem State.Valid.assume (h : State.Valid s v slots width) (t : Test.holds v p) :
    (s.assume p).Valid v slots width :=
  ⟨Facts.add h.facts t,h.bank,h.size,h.measured⟩

end Vive.Compiler.Correspondence.Lexical
