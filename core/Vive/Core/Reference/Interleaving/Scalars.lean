-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Frame
import Vive.Core.Reference.FrameOccupancy.Ready.Scalar
import Vive.Core.Reference.FrameOccupancy.Scalar

/-! Caller preparation and worker execution use the same scalar shapes. -/
namespace Vive.Core.Reference.Interleaving.Scalar
open scoped Vive.Core.Result

def operand (slot : Nat → Option Scalar) : Arg → Option Scalar
  | .lit _ => some .word
  | .reg i => slot i

def Readable (slot : Nat → Option Scalar) (s : Slots) : Prop :=
  ∀ i k, slot i = some k → ∃ v, liveAt s i = .ok v ∧ k.accepts v

theorem Readable.word (h : Readable slot s) (arg : operand slot x = some .word) :
    ∃ w, readArg s x = .ok w := by
  cases x with
  | lit n => exact ⟨n,rfl⟩
  | reg i =>
    obtain ⟨v,atSlot,ok⟩ := h i _ arg
    cases v <;> try contradiction
    simp [readArg,atSlot]

open FrameOccupancy.Composition

private def isInteger : Option Scalar → Bool
  | some .word | some .octet => true
  | _ => false

private theorem Readable.number (h : Readable slot s) (arg : isInteger (operand slot x)) :
    ∃ n, readInteger s x = .ok n := by
  cases x with
  | lit n => exact ⟨n,rfl⟩
  | reg i =>
    cases kind : slot i <;> simp only [operand,kind] at arg <;> try contradiction
    obtain ⟨v,atSlot,ok⟩ := h i _ kind
    rename_i k
    cases k <;> cases v <;> try contradiction
    all_goals simp [readInteger,atSlot]

private def inputs (slot : Nat → Option Scalar) (op : ScalarInstr) :=
  NumericInputs (fun x => operand slot x = some .word) (fun x => isInteger (operand slot x))
    (fun i => slot i = some .octet) (fun p i => slot i = some (.fp p)) op

private instance (slot op) : Decidable (inputs slot op) := by
  cases op <;> simp only [inputs,NumericInputs] <;> infer_instance

private def carrier : Layout → Option Scalar
  | .word => some .word
  | .octet => some .octet
  | .fp p => some (.fp p)
  | _ => none

def result? (slot : Nat → Option Scalar) (op : ScalarInstr) : Option Scalar :=
  if inputs slot op then carrier (scalarLayout op) else none

theorem Readable.execute (h : Readable slot s) (kind : result? slot op = some k) :
    (∃ v, runOp policy s m (.scalar d op) = .ok ⟨true,s.set! d (some v),m⟩ ∧ k.accepts v) ∨
    runOp policy s m (.scalar d op) = .ok ⟨false,s,m⟩ := by
  unfold result? at kind
  split at kind <;> try contradiction
  rename_i valid
  have ran : ∃ x, scalarResult s op = .ok x := by
    refine numericResult valid h.word h.number ?_ ?_
    · intro i arg
      obtain ⟨v,read,ok⟩ := h i .octet arg
      cases v <;> try contradiction
      exact ⟨_,read⟩
    · intro p i arg
      obtain ⟨v,read,ok⟩ := h i (.fp p) arg
      cases v <;> try contradiction
      cases ok
      simp [readFloat,read]
  obtain ⟨v,read⟩ := ran
  cases v with
  | none => exact .inr (by simp [runOp,read] <;> rfl)
  | some x =>
    refine .inl ⟨x,by simp [runOp,read] <;> rfl,?_⟩
    have typed : Shaped [] (scalarLayout op) x := scalar_shaped read
    generalize scalarLayout op = shape at typed kind
    cases shape <;> cases kind <;> cases typed <;> first | exact True.intro | rfl

end Vive.Core.Reference.Interleaving.Scalar
