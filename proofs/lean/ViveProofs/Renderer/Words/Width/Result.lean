-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Width.Bounds

/-! The selected C term produces exactly the bits retained by its
    destination. On a truncated operation only the low input bits
    are required. A small mask also gives a full-width result. -/
namespace ViveProofs.Renderer.Words.Width
open Vive.Core Native Reference
open Vive.C.Scalar
open ScalarC.Workers (small)
open Renderer.Workers (WordVal)
variable {slots : Slots} {g : Lookup} {a b : UInt64} {left right : Expr}
variable {e : Emitter} {pc dst : Nat} {x y : Arg} {f : Bin}

def Form.input (v : Form) (get : Lookup) (arg : Expr) (u : UInt64) : Prop :=
  match v with
  | .scalar | .product => WordVal get arg u
  | .truncated => LowBits.Reads get (small arg) u
  | .literal _ | .bounded => Narrow.Amount get arg u

def rep (trunc : Bool) : IntRep := if trunc then ⟨false,.u32⟩ else IntDomain.word.rep

def kept (trunc : Bool) (x : UInt64) := if trunc then x.toUInt32.toNat else x.toNat

theorem convert (trunc : Bool) (value_ : UInt64) :
    (CType.fixed (rep trunc)).convert value_.toNat = kept trunc value_ := by
  cases trunc
  · exact Workers.word_cast value_
  · exact LowBits.convert value_

def Agrees (trunc : Bool) (get : Lookup) (term : Expr) (u : UInt64) :=
  ∃ t n, Eval get term t n ∧ (CType.fixed (rep trunc)).convert n = kept trunc u

private theorem full (h : Narrow.Amount g left a) : Agrees trunc g left a := by
  obtain ⟨t,eq⟩ := h
  exact ⟨t,a.toNat,eq,convert trunc a⟩

private theorem projected (h : LowBits.Reads g left a) : Agrees true g left a := by
  refine ⟨.u32,_,h,?_⟩
  change (a.toUInt32.toNat : Int) % 2^32 = (a.toUInt32.toNat : Int)
  have lt := a.toUInt32.toNat_lt
  omega

private theorem fits (bounds_ : Bounds e pc slots) (got : readArg slots x = .ok a)
    (pick : e.fits32 pc x) : a.toNat < 2^32 := by
  rcases Bool.or_eq_true_iff.mp pick with local_ | all
  · exact Narrow.below bounds_.atSlot local_ got
  · cases x with
    | lit => contradiction
    | reg i => exact bounds_.literals i (WordNarrow.Selection.contains_iff_mem.mp all) a got

theorem Form.eval {v : Form} (applies : v.applies e pc dst f x y) (bounds_ : Bounds e pc slots)
    (l : readArg slots x = .ok a) (r : readArg slots y = .ok b)
    (lh : v.input g left a) (rh : v.input g right b) :
    Agrees (e.lowWords.contains dst) g (v.term f left right) (f.eval a b) := by
  cases v with
  | scalar => exact full (binary_exact f lh rh)
  | product =>
    cases applies
    exact full ⟨.u64,Product.low (Product.full lh rh)⟩
  | truncated =>
    rcases Bool.or_eq_true_iff.mp applies with modular | bounded
    · obtain ⟨op_,out⟩ := Bool.and_eq_true_iff.mp modular
      rw [out]
      exact projected (LowBits.modular lh rh op_)
    · obtain ⟨op_,fit⟩ := LowWord.bitwise32_fits bounded (fits bounds_ l) (fits bounds_ r)
      exact full ⟨.u32,LowBits.full (LowBits.modular lh rh op_) fit⟩
  | literal k =>
    obtain ⟨rfl,rfl,i,in_,rfl⟩ := applies
    cases r
    exact full (Narrow.literal lh (bounds_.literals i in_ a l) _)
  | bounded =>
    obtain ⟨rfl,_,check⟩ := applies
    obtain ⟨source,count⟩ := caps check
    exact full ⟨.u32,Narrow.bounded_shift lh rh (Narrow.below bounds_.atSlot source l)
      (Narrow.below bounds_.atSlot count r)⟩

end ViveProofs.Renderer.Words.Width
