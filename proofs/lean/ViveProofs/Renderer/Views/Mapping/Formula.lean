-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Limits
import Vive.Core.SSA.WordFacts.Transfer
import ViveProofs.Renderer.Views.Mapping.Expressions

/-! A successful read of a formula produces a known interval and
    bit pattern containing the value of the original C expression. -/
namespace ViveProofs.Renderer.Views.Mapping.Facts
open Vive C.Views.Mapping.Facts
open C.Views (Vars Slots readWord lookup toWord)
open Core.SSA.WordFacts (Matches Known binKnown)
open Workers (WordVal)
variable {frame : C.Views.Mapping.Facts.Frame} {vars : Vars} {slots : Slots}
variable {l r : Known} {x y : UInt64}

def Agrees (frame : C.Views.Mapping.Facts.Frame) (slots : Slots) :=
  ∀ {i known}, frame.lookup i = some known → ∃ v, readWord slots i = some v ∧ Matches known v

theorem operand {v : Input} (live : Agrees frame slots) (h : v.get vars frame = some known) :
    ∃ x, WordVal (lookup vars slots) v.term x ∧ Matches known x := by
  cases v with
  | literal k =>
    cases h
    exact ⟨_,Mapping.literal k,Core.SSA.WordFacts.exact_value k⟩
  | cell _ =>
    obtain ⟨i,key,seen⟩ := Option.bind_eq_some.mp h
    obtain ⟨val,read,ok⟩ := live seen
    exact ⟨_,Renderer.Views.cell key read,ok⟩

private theorem word {get : C.Scalar.Lookup} (got : Eval get e t x.toNat) :
    C.Views.value get e = some x := by
  rw [C.Views.value,got]
  simp [toWord,Workers.word_cast]

private theorem compute {get : C.Scalar.Lookup} {op : Operation} (ok : op.valid l r)
    (lhs : WordVal get a x) (rhs : WordVal get b y) (hx : Matches l x) (hy : Matches r y) :
    C.Views.value get (op.term a b) = some (op.bin.eval x y) := by
  cases op with
  | full f =>
    obtain ⟨_,h⟩ := Words.binary_exact f lhs rhs
    exact word h
  | lowMask =>
    have left := UInt64.le_iff_toNat_le.mp hx.upper
    have right := UInt64.le_iff_toNat_le.mp hy.upper
    simp only [Operation.valid,Bool.or_eq_true,decide_eq_true_eq] at ok
    exact word (Words.LowBits.mask lhs rhs (by omega))

theorem formula {v : Formula} (live : Agrees frame slots) (h : v.get vars frame = some known) :
    ∃ x, C.Views.value (lookup vars slots) v.term = some x ∧ Matches known x := by
  cases v with
  | read arg =>
    obtain ⟨v,read,ok⟩ := operand live h
    exact ⟨_,integer read,ok⟩
  | binary op a b =>
    obtain ⟨l,hl,more⟩ := Option.bind_eq_some.mp h
    obtain ⟨r,hr,more⟩ := Option.bind_eq_some.mp more
    obtain ⟨_,ok,done⟩ := Option.bind_eq_some.mp more
    cases Option.some.inj done
    have valid : op.valid l r := by unfold guard at ok; split at ok <;> first | assumption | contradiction
    obtain ⟨x,lhs,hx⟩ := operand live hl
    obtain ⟨y,rhs,hy⟩ := operand live hr
    exact ⟨_,compute valid lhs rhs hx hy,Core.SSA.WordFacts.binary hx hy _⟩

theorem amount_ok (live : Agrees frame slots) (val : C.Views.value (lookup vars slots) e = some x) :
    Matches (amount vars frame e) x := by
  unfold amount
  cases h : ((read? e).bind fun f => f.val.get vars frame) with
  | none => exact Core.SSA.WordFacts.unknown x
  | some k =>
    obtain ⟨r,_,know⟩ := Option.bind_eq_some.mp h
    obtain ⟨y,read,ok⟩ := formula live know
    rw [r.property,val] at read
    cases Option.some.inj read
    exact ok

end ViveProofs.Renderer.Views.Mapping.Facts
