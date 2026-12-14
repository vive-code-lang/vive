-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Homes
import Vive.Compiler.Correspondence.Framed.EditCall.Literals
import Vive.Core.Reference.FrameOccupancy.Facts

/-! A named actual occupies its own slot, which will receive the
    corresponding reply. A literal occupies a register carrying
    its exact value at the dispatch. -/
namespace Vive.Compiler.Correspondence.Framed.CallOperands
open Core Reference

def operand (s : Slots) : Arg → Option Reference.Value
  | .lit n => some (.word n)
  | .reg i => s[i]!

def agrees (literal_ : Nat → UInt64 → Bool) (i : Nat) : Arg → Bool
  | .lit n => literal_ i n
  | .reg j => i == j

def supplied (literal_ : Nat → UInt64 → Bool) : List Nat → List Arg → Bool
  | [],[] => true
  | i::is,a::xs => agrees literal_ i a && supplied literal_ is xs
  | _,_ => false

private theorem literal (h : readArg s (.reg i) = .ok n) : s[i]! = some (.word n) := by
  obtain ⟨v,live,ok⟩ := Result.bind_ok h
  cases v <;> try contradiction
  cases ok
  exact FrameOccupancy.Composition.source_slot live

def availableFrom (g : Checked) (q : CheckedProc) (homes : Nat → Frame.Homes.Facts) (pc i : Nat) (n : UInt64) :=
  Frame.Homes.sameWord (homes pc) (.reg i) (.lit n) || EditCall.Literals.hoisted g q pc i n

abbrev available (g : Checked) (q : CheckedProc) := availableFrom g q (Frame.Homes.known q)

def Holds (literal_ : Nat → UInt64 → Bool) (s : Slots) := ∀ i n, literal_ i n → s[i]! = some (.word n)

theorem available_holds (width : start.size = q.decl.slots.length) (visit : Frame.Order.Actual g q policy start pc s log) :
    Holds (available g q pc) s := by
  intro i n ok
  cases Bool.or_eq_true_iff.mp ok with
  | inl h => exact literal (Frame.Homes.same_read h (Frame.Homes.knowledge width visit.visit))
  | inr h => exact EditCall.Literals.hoisted_value h width visit

theorem agrees_value (h : agrees facts i a) (known : Holds facts s) : s[i]! = operand s a := by
  cases a with
  | reg j => have e : i = j := eq_of_beq h; cases e; rfl
  | lit n => exact known _ _ h

theorem values (ok : supplied facts actual want = true) (known : Holds facts s) :
    actual.map (fun i => s[i]!) = want.map (operand s) := by
  induction actual generalizing want with
  | nil => cases want <;> first | rfl | contradiction
  | cons i is ih =>
    cases want with
    | nil => contradiction
    | cons a xs =>
      obtain ⟨head,tail_⟩ := Bool.and_eq_true_iff.mp ok
      rw [List.map_cons,List.map_cons,agrees_value head known,ih tail_]

theorem position {j i : Nat} (ok : supplied facts actual want = true) (held : want[j]? = some (.reg i)) : actual[j]? = some i := by
  induction actual generalizing want j with
  | nil => cases want <;> simp_all [supplied]
  | cons a as ih =>
    cases want with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨head,tail_⟩ := Bool.and_eq_true_iff.mp ok
      cases j with
      | zero => cases held; exact congrArg some (eq_of_beq head)
      | succ j => exact ih tail_ held

end Vive.Compiler.Correspondence.Framed.CallOperands
