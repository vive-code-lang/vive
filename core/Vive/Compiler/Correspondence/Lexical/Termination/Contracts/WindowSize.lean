-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.Consumption
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.Stride

/-! A fixed-size byte window has at most eight bytes of room. Successful
    partial returns consume a positive count when room is positive,
    even on a short multibyte suffix. A recurrent scan always advances
    within the remaining room. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Contracts
open Symbolic
namespace Window

def Room (room limit pos : UInt64) :=
  limit.toNat = min room.toNat 8 ∧ pos.toNat ≤ limit.toNat

def Inside (v : Lexical.Inputs) := Room (v 3) (v 0) (v 1)

def left := Term.bin .sub (.input 0) (.input 1)

theorem remaining (h : Inside v) : (left.eval v).toNat = (v 0).toNat - (v 1).toNat := by
  change (v 0 - v 1).toNat = _
  have := h.2
  have := (v 0).toNat_lt
  rw [UInt64.toNat_sub]
  omega

def CheckedTerm (p : Lexical.Inputs → UInt64 → Prop) (cs : Conditions) (t : Term) :=
  ∀ {v}, Holds v cs → Inside v → p v (t.eval v)

private def complete (v : Lexical.Inputs) (x : UInt64) := Consumption.bounded (v 3) x

private def near (cs : Conditions) : Bool :=
  (List.range 4).any (fun k => Test.mk .atLeast (.lit k.toUInt64) left ∈ cs)

private theorem small (h : near cs) (ok : Holds v cs) : (left.eval v).toNat < 4 := by
  obtain ⟨k,limit,test⟩ := List.any_eq_true.mp h
  have := List.mem_range.mp limit
  have yes : (left.eval v).toNat ≤ k.toUInt64.toNat := ok _ (of_decide_eq_true test)
  rw [UInt64.toNat_ofNat_of_lt' (show k<2^64 by omega)] at yes
  omega

def finish (cs : Conditions) (t : Term) : Option (PLift (CheckedTerm complete cs t)) :=
  if h : Test.mk .equal t (.input 0) ∈ cs then
    some ⟨by
      intro v ok inv
      have eq : (t.eval v).toNat = (v 0).toNat := ok _ h
      unfold complete Consumption.bounded
      have := inv.1
      omega⟩
  else if h : t = .lit 8 ∧ Test.mk .equal left (.lit 8) ∈ cs then
    some ⟨by
      intro v ok inv
      have eq : (left.eval v).toNat=8 := ok _ h.2
      rw [remaining inv] at eq
      rw [h.1]
      have := inv.1
      change 8 ≤ 8 ∧ 8 ≤ (v 3).toNat ∧ (8=0 → _)
      omega⟩
  else if h : t = .input 1 ∧ (Test.mk .equal left (.lit 0) ∈ cs ∨ (Test.mk .less (.input 0) (.input 3) ∈ cs ∧ near cs)) then
    some ⟨by
      intro v ok inv
      have := inv.1
      have := inv.2
      rw [h.1]
      change Consumption.bounded (v 3) (v 1)
      unfold Consumption.bounded
      rcases h.2 with done|⟨full,tail⟩
      · have eq : (left.eval v).toNat=0 := ok _ done
        rw [remaining inv] at eq
        omega
      · have eq : (v 0).toNat < (v 3).toNat := ok _ full
        have n := small tail ok
        rw [remaining inv] at n
        omega⟩
  else none

private def size (v : Lexical.Inputs) (x : UInt64) :=
  0 < x.toNat ∧ x.toNat ≤ (left.eval v).toNat

private def stride (cs : Conditions) (s : Term) : Option (PLift (CheckedTerm size cs s)) :=
  if h : s = Stride.minimum left (Stride.packed (.input 4)) ∧
      Test.mk .different left (.lit 0) ∈ cs ∧ Test.mk .less (Stride.top (.input 4)) (.lit 128) ∈ cs then
    some ⟨by
      intro v ok _
      rw [h.1]
      have diff : (left.eval v).toNat ≠ 0 := ok _ h.2.1
      exact Stride.clipped (by omega) (ok _ h.2.2)⟩
  else match s with
    | .lit k => if hit : 0 < k.toNat ∧ Test.mk .less (.lit (k.toNat-1).toUInt64) left ∈ cs then
        some ⟨by
          intro v ok _
          have lt : (k.toNat-1).toUInt64.toNat < (left.eval v).toNat := ok _ hit.2
          rw [UInt64.toNat_ofNat_of_lt' (show k.toNat-1<2^64 by have := k.toNat_lt; omega)] at lt
          exact ⟨hit.1,show k.toNat ≤ (left.eval v).toNat by omega⟩⟩
      else none
    | _ => none

def moves (v : Lexical.Inputs) (x : UInt64) :=
  (v 1).toNat < x.toNat ∧ x.toNat ≤ (v 0).toNat

def grows (cs : Conditions) : (t : Term) → Option (PLift (CheckedTerm moves cs t))
  | .bin .add (.input 1) s => do
    let h ← stride cs s
    return ⟨by
      intro v ok inv
      have size := h.down ok inv
      have pos := size.1
      have room := size.2
      rw [remaining inv] at room
      have := inv.2
      have := (v 0).toNat_lt
      change moves v ((v 1) + s.eval v)
      unfold moves
      rw [UInt64.toNat_add]
      omega⟩
  | _ => none

end Window

end Contracts

end Termination

end Vive.Compiler.Correspondence.Lexical
