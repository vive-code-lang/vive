-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Frame

/-! Caller preparation and worker execution use the same scalar shapes. -/
namespace Vive.Core.Reference.Interleaving.Scalar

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
    simp [readArg,atSlot,bind,Except.bind,pure,Except.pure]

private theorem Readable.number (h : Readable slot s) (arg : (operand slot x).isSome) :
    ∃ n, readInteger s x = .ok n := by
  cases x with
  | lit n => exact ⟨n,rfl⟩
  | reg i =>
    obtain ⟨k,kind⟩ := Option.isSome_iff_exists.mp arg
    obtain ⟨v,atSlot,ok⟩ := h i k kind
    cases k <;> cases v <;> try contradiction
    all_goals simp [readInteger,atSlot,bind,Except.bind,pure,Except.pure]

def result? (slot : Nat → Option Scalar) : ScalarInstr → Option Scalar
  | .copy i => slot i
  | .integer f x y =>
    if (operand slot x).isSome ∧ (operand slot y).isSome then some (.integer f.dst) else none
  | .octetOfWord x => if operand slot x = some .word then some .octet else none
  | .wordOfOctet i => if slot i = some .octet then some .word else none
  | _ => none

theorem Readable.execute (h : Readable slot s) (kind : result? slot op = some k) :
    (∃ v, runOp policy s m (.scalar d op) = .ok ⟨true,s.set! d (some v),m⟩ ∧ k.accepts v) ∨
    runOp policy s m (.scalar d op) = .ok ⟨false,s,m⟩ := by
  cases op <;> simp only [result?] at kind <;> try contradiction
  case copy i =>
    obtain ⟨v,seen,ok⟩ := h i k kind
    exact .inl ⟨v,by simp [runOp,scalarResult,seen,bind,Except.bind,pure,Except.pure],ok⟩
  all_goals split at kind <;> cases kind
  case integer f x y args =>
    obtain ⟨u,hu⟩ := h.number args.1
    obtain ⟨v,hv⟩ := h.number args.2
    cases result : f.eval u v with
    | none => exact .inr (by simp [runOp,scalarResult,hu,hv,result,bind,Except.bind,pure,Except.pure])
    | some n =>
      refine .inl ⟨integerValue f.dst n,by simp [runOp,scalarResult,hu,hv,result,bind,Except.bind,pure,Except.pure],?_⟩
      unfold integer integerValue
      split <;> exact True.intro
  case octetOfWord x arg =>
    obtain ⟨w,hw⟩ := h.word arg
    by_cases ok : w.toNat < 256
    · exact .inl ⟨.octet w.toUInt8,by simp [runOp,scalarResult,hw,ok,bind,Except.bind,pure,Except.pure],True.intro⟩
    · exact .inr (by simp [runOp,scalarResult,hw,ok,bind,Except.bind,pure,Except.pure])
  case wordOfOctet i arg =>
    obtain ⟨v,seen,ok⟩ := h i _ arg
    cases v <;> try contradiction
    rename_i n
    exact .inl ⟨.word n.toUInt64,by simp [runOp,scalarResult,seen,bind,Except.bind,pure,Except.pure],True.intro⟩

end Vive.Core.Reference.Interleaving.Scalar
