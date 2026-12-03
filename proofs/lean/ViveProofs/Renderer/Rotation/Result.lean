-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Rotation.Setup

/-! Defined execution of the entire result arm in the specialized
    prefix. The number stored in the destination is the final Core
    word, whether the branch computes a circular permutation or a
    wide shift. -/
namespace ViveProofs.Renderer.Rotation.Result
open Vive.Core.IR (WordWidth)
open Vive.Core.MaskedRotate (rotateLane assemble)
open Vive.C.Scalar (Expr Store Address Number truth)
open Vive.C.Scalar.Rotation (source amount start steps above low index rotated state add Locals Lane Finish)
open Vive.C.Scalar.Rotation renaming finish → arm
open Unsigned (ty U Fits)
open Setup (num incoming distance high)
variable {w : WordWidth} {addr : Address} {s : Store} {x n : UInt64} {left native_ : Bool}

abbrev narrow (w : WordWidth) (x : UInt64) := x.toNat % 2^w.bits
abbrev k (w : WordWidth) (n : UInt64) := Counts.localCount w (incoming n)
abbrev turn (w : WordWidth) (left : Bool) (x n : UInt64) := rotateLane w.bits x.toNat (incoming n) left

def completed (w : WordWidth) (left : Bool) (x n : UInt64) : Locals :=
  Setup.initial w left x n ++ [num w (narrow w x),num .u32 (k w n),num w (turn w left x n)]

theorem field (small : w ≠ .u64) (val : U g low w (narrow w x)) (cnt : U g index .u32 (k w n)) :
    (arm w left native_).field.eval g w = some (num w (turn w left x n)) := by
  cases native_
  · exact Field.portable small val cnt left
  have calc_ := Field.builtin small x.toNat (incoming n) left
  unfold Unsigned.U Unsigned.Val Eval at val cnt
  simp only [Vive.C.Scalar.Rotation.finish,if_true,Lane.eval,val,cnt,Option.bind_eq_bind,Option.some_bind,Option.pure_def]
  exact congrArg some calc_

theorem locals (small : w ≠ .u64) :
    (arm w left native_).inner w s addr (Setup.initial w left x n) = some (completed w left x n) := by
  let vars := Setup.initial w left x n
  let more := vars ++ [num w (narrow w x)]
  let all_ := more ++ [num .u32 (k w n)]
  let f := arm w left native_
  have v : U ((state s vars).lookup addr) source .u64 x.toNat := rfl
  have r₁ : add s addr vars (ty w) f.input = some more := Setup.push (Unsigned.cast v w) (Unsigned.mod_fits w _)
  have c : U ((state s more).lookup addr) start .u32 (incoming n) := rfl
  have h : k w n < 32 := Counts.bounded small (incoming n)
  have r₂ : add s addr more .u32 f.index = some all_ :=
    Setup.push (Counts.local_val small c (Setup.narrow _ (Setup.inc n))) (Setup.narrow _ (by omega))
  have r₃ : f.field.eval ((state s all_).lookup addr) w = some (num w (turn w left x n)) :=
    field small rfl rfl
  change f.inner w s addr vars = _
  change add _ _ _ (Vive.C.Scalar.Rotation.ty w) _ = _ at r₁
  simp only [Finish.inner,r₁,r₂,r₃,Option.bind_eq_bind,Option.some_bind,Option.pure_def]
  rfl

theorem test (small : w ≠ .u64) :
    (arm w left native_).test.eval ((state s (Setup.initial w left x n)).lookup addr) =
      some (truth (distance w left n ≤ w.bits)) := by
  have sh : U ((state s (Setup.initial w left x n)).lookup addr) steps .u32 (distance w left n) := rfl
  have t := eval_binary .le sh (Counts.width small)
  unfold Vive.C.Scalar.binary at t
  change _ = some (truth ((ty .u32).convert (distance w left n) ≤ (ty .u32).convert w.bits)) at t
  have bound := Unsigned.limit small
  rw [Unsigned.convert (Setup.narrow _ (Setup.dist w left n)),Unsigned.convert (Setup.narrow w.bits (by omega))] at t
  simpa only [Vive.C.Scalar.Rotation.finish,Vive.C.Scalar.Rotation.fits,Int.ofNat_le] using t

def value (w : WordWidth) (left : Bool) (x n : UInt64) :=
  assemble w.bits x.toNat (distance w left n) (turn w left x n)

def width (w : WordWidth) (left : Bool) (n : UInt64) : WordWidth := if distance w left n ≤ w.bits then .u32 else .u64

theorem complete (small : w ≠ .u64) :
    (arm w left native_).eval w s addr (Setup.initial w left x n) =
      some (num (width w left n) (value w left x n)) := by
  by_cases short : distance w left n ≤ w.bits
  · have write_ : U ((state s (completed w left x n)).lookup addr) (arm w left native_).short .u32
        (value w left x n) :=
      Assemble.inside small rfl rfl rfl (Field.fit w x.toNat (incoming n) left) short
    simp only [Finish.eval,test small,short,decide_true,Option.bind_eq_bind,Option.some_bind,
      show ((truth true).val == 0) = false from rfl,Bool.false_eq_true,if_false,locals small,width,if_true]
    exact write_
  · have write_ : U ((state s (Setup.initial w left x n)).lookup addr) (arm w left native_).long .u64
        (value w left x n) :=
      Assemble.outside small rfl x.toNat_lt rfl (Setup.dist w left n) (by omega)
    simp only [Finish.eval,test small,short,decide_false,Option.bind_eq_bind,Option.some_bind,
      show ((truth false).val == 0) = true from rfl,if_true,Option.pure_def,width,if_false]
    unfold U Unsigned.Val Eval at write_
    rw [write_]; rfl

theorem agrees (run : Vive.Core.MaskedRotate.Run) (small : run.width ≠ .u64) :
    (arm run.width run.leftFirst native_).eval run.width s addr (Setup.initial run.width run.leftFirst x n) =
      some (num (width run.width run.leftFirst n) (values run x n).result.toNat) := by
  rw [complete small,show value _ _ _ _ = _ from Assemble.result run small x n]

end ViveProofs.Renderer.Rotation.Result
