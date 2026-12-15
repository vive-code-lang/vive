-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Readback
import ViveProofs.Renderer.Statement

/-! The word expression selected by the scalar instruction renderer. -/
namespace ViveProofs.Renderer.Words.Emission
open Vive.Core Native
open Vive.C (Statement go)
open Vive.C.Scalar (Expr)
open Renderer.Statement (plain)
open Readback (Prefix)
open ScalarC.Workers (wordBinary)
open ScalarC (homes)

def line (dest rhs : String) (yes : Nat) : Statement :=
  (Vive.C.Statement.text (dest ++ " = " ++ rhs ++ ";") ++ " ") ++ go yes

def assignment (e : Emitter) (f : Bin) (dst : Nat) (x y : Arg) (yes : Nat) : Statement :=
  line (e.place dst) (Vive.C.binary f (e.arg x) (e.arg y) e.helperPrefix) yes

def smallShift (e : Emitter) (pc : Nat) (x y : Arg) : Bool :=
  let cap := fun v => (e.storedWords.upper? pc v).getD StoredWord.wordMax
  WordNarrow.fitsShift32 (cap x) (cap y)

def staysWide (e : Emitter) (pc : Nat) : Bin → Arg → Arg → Prop
  | .mul, x, y => e.afterHigh pc x y = false
  | .shr, .reg i, .lit k => WordNarrow.shift? e.narrowWords i k = none
  | .shr, x, .reg j => smallShift e pc x (.reg j) = false
  | _,_,_ => True

def ordinary (e : Emitter) (pc dst : Nat) (f : Bin) (x y : Arg) (yes : Nat) :=
  e.debugInfo.any (·.stepping) ∨
  WordProducts.followedBy? e.proc f dst x y yes = none ∧
  e.narrowBinary pc dst f x y = false ∧
  staysWide e pc f x y ∧ MaskedRotate.afterShift? e.proc f dst x y yes = none

variable {e : Emitter} {pc dst yes no : Nat} {x y : Arg}

theorem ordinary_lanes : ordinary e pc dst (.lanes op w) x y yes := .inr ⟨rfl,rfl,True.intro,rfl⟩
theorem ordinary_shift : ordinary e pc dst (.ashr w) x y yes := .inr ⟨rfl,rfl,True.intro,rfl⟩
theorem ordinary_order : ordinary e pc dst .order x y yes := .inr ⟨rfl,rfl,True.intro,rfl⟩

theorem emits (h : ordinary e pc dst f x y yes) :
    Instructions.emitOp e plans pc (.bin f dst x y) yes no body gate fp window =
      .ok (assignment e f dst x y yes) := by
  unfold Instructions.emitOp Emitter.wordBinary
  cases step_ : e.debugInfo.any (·.stepping)
  · obtain ⟨pair,low,wide,rotate⟩ := h.resolve_left (by simp [step_])
    simp only [step_,Bool.false_eq_true,↓reduceIte,pair,low,rotate]
    cases f <;> try rfl
    all_goals cases y <;> cases x <;> simp only [staysWide,smallShift] at wide <;>
      simp only [wide,Bool.false_eq_true,↓reduceIte] <;> rfl
  · simp only [step_,↓reduceIte]
    rfl

end ViveProofs.Renderer.Words.Emission
