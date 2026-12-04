-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Affine.Narrow
import ViveProofs.Renderer.Views.Mapping.Expressions
import ViveProofs.Renderer.Words.LowBits

/-! Relate the two assignments after the destination's C storage
    conversion, including undefined evaluation of missing inputs. -/
namespace ViveProofs.Renderer.Views.Affine
open Vive C.Views C.Views.Affine
open C.Scalar (Expr Place)
open Core.Native.ScalarC.Workers (wordBinary small)
variable {vars : Vars} {s : Slots} {x : C.Views.Affine.Width}

private theorem missing {p : Place} (pos : number? vars p = some i) (read : readWord s i = none) :
    (Counted.operand p).eval (lookup vars s) = none := by
  cases p
  case field => simp [number?] at pos
  all_goals simp [Counted.operand,Expr.eval,lookup,pos,read]

private theorem malformed {get : C.Scalar.Lookup} (op : Core.Bin) (ok : Core.LowWord.modular op) (bad : a.eval get = none) :
    (wordBinary op a b).eval get = none := by
  cases op <;> first | contradiction | simp [wordBinary,Expr.eval,bad]

private theorem absent (key : number? vars x.place = some x.i) (code : Core.LowWord.modular x.op) (read : readWord s x.i = none) :
    value (lookup vars s) (x.full vars) = none ∧ value (lookup vars s) x.low = none := by
  have bad := missing key read
  have wide_ : (x.input vars).eval (lookup vars s) = none := by
    unfold Width.input
    split <;> simp [Expr.eval,bad]
  have short : (small (Counted.operand x.place)).eval (lookup vars s) = none := by simp [small,Expr.eval,bad]
  simp [value,Width.full,Width.low,malformed _ code wide_,malformed _ code short]

private theorem unsigned {get : C.Scalar.Lookup} (got : Eval get e t a.toNat) :
    value get e = some (a : UInt64) := by
  rw [value,got]
  simp [toWord,Workers.word_cast]

private theorem result (key : number? vars x.place = some x.i) (code : Core.LowWord.modular x.op) (read : readWord s x.i = some a) :
    value (lookup vars s) (x.full vars) = some (x.op.eval a x.k) ∧
    value (lookup vars s) x.low = some (x.op.eval a x.k).toUInt32.toUInt64 := by
  have arg := numberCell key read
  have asWide : Workers.WordVal (lookup vars s) (x.input vars) a := by
    unfold Width.input
    cases h : word32 vars x.i <;> simp [h] at arg
    · exact arg
    · simp only [if_true,Workers.WordVal,Eval,Counted.operand]
      rw [Expr.eval,arg]
      simp [C.Scalar.converted,Workers.word_cast]
  have lit := Mapping.literal (get:=lookup vars s) x.k
  obtain ⟨_,v⟩ := Words.binary_exact x.op asWide lit
  have narrow := Words.LowBits.modular (Words.LowBits.cast arg) (Words.LowBits.cast lit) code
  refine ⟨unsigned v,unsigned (t:=.u32) ?_⟩
  simpa only [Words.LowBits.Reads,Words.LowBits.number,Width.low,Counted.operand,Eval,UInt32.toNat_toUInt64] using narrow

theorem pair (ok : matchingWidth vars p a b) :
    (Block.assign p a k).eval vars s heap host = (Block.assign p b k).eval vars s heap host := by
  unfold matchingWidth at ok
  split at ok
  · contradiction
  · rename_i x _
    obtain ⟨rfl,rfl,key,dst,code,fit⟩ := ok
    cases v : readWord s x.i
    · obtain ⟨l,r⟩ := absent key code v
      simp [Block.eval,l,r]
    · rename_i a
      obtain ⟨l,r⟩ := result key code v
      have eq : convert (word32 vars x.dst) (x.op.eval a x.k) = convert (word32 vars x.dst) (x.op.eval a x.k).toUInt32.toUInt64 := by
        rcases fit with fit|⟨band,low⟩
        · apply UInt64.toNat_inj.mp
          simp only [convert,fit,if_true,UInt32.toNat_toUInt64,UInt64.toNat_toUInt32,Nat.mod_mod]
        · rw [band]
          have cap := Words.LowBits.bounded_mask (a:=a) (.inr low)
          have same : (a &&& x.k).toUInt32.toUInt64 = (a &&& x.k) := UInt64.toNat_inj.mp (by rw [UInt32.toNat_toUInt64,UInt64.toNat_toUInt32,Nat.mod_eq_of_lt cap])
          simp only [Core.IR.Bin.eval,same]
      simp only [Block.eval,l,r,Option.bind_eq_bind,Option.some_bind,putWord,dst,eq]

end ViveProofs.Renderer.Views.Affine
