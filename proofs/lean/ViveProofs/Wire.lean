-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Wire.Binary64
import ViveProofs.Wire.Hex
import Vive.Compiler.HostCall.Typed
import Vive.Core.IR.Integer.Encoding

/-! Exact transport between a JSON integer and a checked scalar carrier. -/
namespace ViveProofs.Wire
open Lean Vive.Core Vive.Compiler.HostCall Vive.Surface.Driver

variable {s : Slot} {t : Ty} {d : IntDomain} {n : Int} {j : Json}

theorem integer_input (ty : s.ty.intDomain? = some d) (json : Integer n j)
    (word : InWord n) (allowed : d.contains n) :
    Argument.ofJson s j names = .ok ⟨s.name,.word d.rep (intWord n)⟩ := by
  have input := (inputInteger_iff j n).2 ⟨json,word⟩
  delta Argument.ofJson
  rw [ty, input]
  simp only [allowed, ↓reduceIte]

theorem accepts_integer (ty : s.ty.intDomain? = some d) :
    (Argument.ofJson s j names).isOk ↔ ∃ n, Integer n j ∧ InWord n ∧ d.contains n := by
  constructor
  · delta Argument.ofJson
    rw [ty]
    intro ok
    cases h : inputInteger? j with
    | none => rw [h] at ok; contradiction
    | some n =>
      obtain ⟨json,word⟩ := (inputInteger_iff _ _).1 h
      refine ⟨n,json,word,?_⟩
      rw [h] at ok
      cases yes : d.contains n <;> simp_all only [Bool.false_eq_true, ↓reduceIte, Except.isOk, Except.toBool]
  · rintro ⟨n,json,word,allowed⟩
    rw [integer_input ty json word allowed]
    rfl

theorem integer_output (ty : t.intDomain? = some d) (w : UInt64) :
    scalarJson t w = integerJson (d.rep.decode w) := by
  cases t <;> simp [Ty.intDomain?] at ty <;> subst d <;> rfl

/-- If the worker returns the original bits with the same declared
    type, the host gets the same JSON integer back. -/
theorem integer_call (ty : s.ty.intDomain? = some d) (json : Integer n j)
    (word : InWord n) (fits : d.rep.lower ≤ n ∧ n ≤ d.rep.upper) (allowed : d.contains n) :
    Argument.ofJson s j names = .ok ⟨s.name,.word d.rep (intWord n)⟩ ∧
      scalarJson s.ty (intWord n) = j := by
  refine ⟨integer_input ty json word allowed, ?_⟩
  rw [integer_output ty, IntRep.decode_intWord _ _ fits]
  exact ((integerJson_iff ..).1 json).symm

theorem boolean_call (ty : s.ty = .boolean) (b : Bool) :
    Argument.ofJson s (.bool b) names = .ok ⟨s.name,.boolean b⟩ ∧
      scalarJson s.ty (if b then 1 else 0) = .bool b := by
  delta Argument.ofJson
  rw [ty]
  cases b <;> constructor <;> rfl

end ViveProofs.Wire
