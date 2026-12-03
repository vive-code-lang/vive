-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Alignment
import ViveProofs.Optimization.BitDemand.Operands

/-! Projection preserves occupied slots, word operands and the descriptors needed by guarded memory accesses. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open Reference Vive.Core.BitDemand.Flow

inductive Together {α β} (r : α → β → Prop) : Result α → Result β → Prop where
  | ok (rel : r a b) : Together r (.ok a) (.ok b)
  | error : Together r (.error e) (.error e)

namespace Together

theorem same {r : α → α → Prop} (rel : ∀ x, r x x) (res : Result α) : Together r res res := by
  cases res
  · exact .error
  · exact .ok (rel _)

theorem equal {x y : Result α} (h : Together Eq x y) : x = y := by
  cases h with
  | ok e => rw [e]
  | error => rfl

theorem bind (h : Together r x y) (use : ∀ a b, r a b → Together t (f a) (g b)) :
    Together t (x >>= f) (y >>= g) := by
  cases h with
  | ok e => exact use _ _ e
  | error => exact .error

theorem shared {x y : Result α} (h : x = y) (use : ∀ a, Together t (f a) (g a)) :
    Together t (x >>= f) (y >>= g) := by
  cases h
  cases x <;> first | exact .error | exact use _

theorem implies (h : Together r x y) (use : ∀ a b, r a b → t a b) : Together t x y := by
  cases h with
  | ok e => exact .ok (use _ _ e)
  | error => exact .error

theorem inspect (h : Together r x y) (got : x = .ok a) : ∃ b, y = .ok b ∧ r a b := by
  cases got
  cases h with | ok e => exact ⟨_,rfl,e⟩

end Together

theorem KnownAt.unknown (x : UInt64) : KnownAt {} x := by
  have bound : x ≤ all := by
    apply UInt64.le_iff_toNat_le.mpr
    have := x.toNat_lt
    change x.toNat ≤ 18446744073709551615
    omega
  exact ⟨UInt64.zero_le,bound,by simp,by simp⟩

theorem KnownAt.literal (v : UInt64) : KnownAt (SSA.WordFacts.literal v) v := by
  refine ⟨UInt64.le_refl _,UInt64.le_refl _,?_,fun h => h⟩
  intro i h
  simp [SSA.WordFacts.literal] at h
  exact h.2

variable {s t : Slots} {need : Need} {i : Nat}

theorem live (cell : CellBits mask s[i]?.join t[i]?.join) : Together (ValueBits mask) (liveAt s i) (liveAt t i) := by
  unfold liveAt
  generalize s[i]?.join = a, t[i]?.join = b at *
  cases cell with
  | none => exact .error
  | some r => exact .ok r

def Operand (a : Arg) (m : UInt64) (x y : UInt64) := Agrees m x y ∧ Both (known a) x y

private theorem register (a : Agrees m x y) : Operand (.reg i) m x y := ⟨a,.unknown _,.unknown _⟩

theorem Aligned.operand (h : Aligned (read d arg mask) s t) : Together (Operand arg mask) (readArg s arg) (readArg t arg) := by
  cases arg with
  | lit n => exact .ok ⟨.refl,.literal _,.literal _⟩
  | reg i =>
    exact (live h.observed).bind (fun _ _ r => by
      cases r with
      | same => exact .same (fun _ => register .refl) _
      | word q => exact .ok (register q)
      | ref _ => exact .error)

theorem Aligned.arg {arg : Arg} (h : Aligned (read d arg all) s t) : readArg s arg = readArg t arg :=
  (h.operand.implies (fun _ _ r => complete.mp r.1)).equal

private theorem unit {α : Type} {f : Value → Result α} (h : Aligned need s t) (use : ∀ a b, ValueBits (need i) a b → f a = f b) :
    (liveAt s i >>= f : Result α) = (liveAt t i >>= f) := by
  apply Together.equal
  exact (live (h.cell i)).bind (fun a b r => by rw [use a b r]; exact .same Eq.refl _)

theorem Aligned.view (h : Aligned need s t) (i : Nat) : readByteView s i = readByteView t i := by
  unfold readByteView
  apply unit h
  intro _ _ r
  cases r <;> rfl

theorem Aligned.length (h : Aligned need s t) (i : Nat) : readLength s i = readLength t i := by
  unfold readLength
  apply unit h
  intro _ _ r
  cases r <;> try rfl
  case ref r => cases r <;> rfl

theorem place (cell : CellBits mask s[i]?.join t[i]?.join) (indirect : Bool) :
    Together (ValueBits mask) (readPlace s i ⟨indirect,[]⟩) (readPlace t i ⟨indirect,[]⟩) := by
  have root : Together (ValueBits mask) (readRoot s i indirect) (readRoot t i indirect) := by
    unfold readRoot
    refine (live cell).bind ?_
    intro a b r
    cases indirect
    · exact .ok r
    · cases r with
      | same => exact .same (fun _ => .same) _
      | ref r => exact .ok r
      | word _ => exact .error
  exact root.bind (fun _ _ r => .ok r)

end ViveProofs.Optimization.BitDemand
