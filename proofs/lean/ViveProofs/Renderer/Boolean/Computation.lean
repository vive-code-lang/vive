-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Boolean
import Vive.Core.Reference.Primitive.Eval
import Vive.Core.Typing.Operands
import ViveProofs.Renderer.Plain.Block

/-! Boolean C operands and logical reference slots represent the
    same truth values at each use site. -/
namespace ViveProofs.Renderer.Boolean
open Vive.Core

open Native Reference
open ScalarC.Boolean (Form value)
open Vive.C.Scalar

def resultType : ScalarInstr → CType
  | .wordOfBool _ => .u64
  | _ => .boolean

theorem output (form : Form home op rhs ty) : ty = resultType op := by cases form <;> rfl

theorem bound (src : ScalarC.Boolean.sourceAt vars i = some p) :
    ∃ v, vars i = some v ∧ v.ty = .boolean ∧ v.place = p := by
  unfold ScalarC.Boolean.sourceAt at src
  cases mem : vars i with
  | none => simp [mem] at src
  | some v =>
    by_cases ty : v.ty = .boolean
    · exact ⟨v,rfl,ty,by simpa [mem,ty,guard] using src⟩
    · simp [mem,guard,ty] at src
      contradiction

def Input (slots : Slots) (get : Lookup) (slot : Nat) (p : Place) :=
  ∃ b, readArg slots (.reg slot) = .ok (intWord (value b)) ∧ Eval get (.load (.outer p)) .boolean (value b)

def Inputs (home : Nat → Option Place) (slots : Slots) (get : Lookup) (dst : Nat) (op : ScalarInstr) :=
  ∀ i p, (.read,i) ∈ (Typing.operands (.scalar dst op)).1 → home i = some p → Input slots get i p

theorem fits (b : Bool) (t : CType) : t.Fits (value b) := by
  cases b <;> first | exact fits_zero _ | exact Plain.fits_one _

theorem computes {get : Lookup} (form : Form home op rhs ty) (live : Inputs home slots get dst op) :
    ∃ b, scalarResult slots op = .ok (some (.word (intWord (value b)))) ∧ Plain.Stores get rhs ty (value b) := by
  cases form with
  | literal b =>
    refine ⟨b,?_,⟨.int,value b⟩,?_,convert_id (fits b .boolean)⟩ <;> cases b <;> rfl
  | widen bound =>
    obtain ⟨b,read_,src⟩ := live _ _ (.head _) bound
    refine ⟨b,?_,_,eval_cast_eq src (fits b .u64),convert_id (fits b .u64)⟩
    simp [scalarResult,read_,bind,Except.bind,pure,Except.pure]
  | xor left right =>
    obtain ⟨a,ax,ex⟩ := live _ _ (.tail _ (.head _)) left
    obtain ⟨b,by_,ey⟩ := live _ _ (.head _) right
    refine ⟨a != b,?_,truth (a != b),?_,convert_id (fits (a != b) .boolean)⟩
    · rw [scalarResult,ax,by_]
      cases a <;> cases b <;> rfl
    · rw [eval_binary .ne ex ey]
      cases a <;> cases b <;> rfl

end ViveProofs.Renderer.Boolean
