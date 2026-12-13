-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.IntegerOp
import Vive.Surface.Syntax.Cursor

/-! S-EXPR-001. These are the binary operators of the production value
    profile. The range marker at precedence five delimits counts and
    windows. The value parser handles it in those separate forms. -/

namespace ViveProofs.Parser
open Vive.Surface
open Vive.Surface.Parser (power)

def precedences : List (String × Nat) :=
  [("||",1), ("&&",2), ("==",4), ("!=",4), ("<",4), ("<=",4), (">",4), (">=",4),
   ("|",6), ("^",7), ("&",8), ("<<",9), (">>",9), ("<<%",9), (">>%",9),
   ("+",10), ("-",10), ("+%",10), ("-%",10), ("*",11), ("/",11), ("%",11), ("*%",11)]

def priority (w : String) : Nat :=
  ((precedences.find? (·.1 == w)).map Prod.snd).getD 0

theorem priority_mem (h : 0 < priority name) : (name, priority name) ∈ precedences := by
  cases eq : precedences.find? (·.1 == name) with
  | none => simp [priority, eq] at h
  | some pair =>
    obtain ⟨spelling, n⟩ := pair
    have same := List.find?_some eq
    cases beq_iff_eq.mp same
    simpa only [priority, eq, Option.map_some, Option.getD_some] using List.mem_of_find?_eq_some eq

theorem numeric_iff : (IntegerOp.parse? word).isSome ↔ 5 ≤ priority word := by
  constructor
  · intro hit
    unfold IntegerOp.parse? at hit
    split at hit <;> try decide +kernel
    unfold IntegerOp.shift? at hit
    split at hit <;> first | decide +kernel | contradiction
  · intro h
    have all : ∀ row ∈ precedences, 5 ≤ row.2 → (IntegerOp.parse? row.1).isSome := by decide +kernel
    exact all _ (priority_mem (by omega)) h

theorem priority_iff (h : 0 < p) : priority name = p ↔ (name,p) ∈ precedences := by
  constructor
  · rintro rfl
    exact priority_mem h
  · have exact_ : ∀ row ∈ precedences, priority row.1 = row.2 := by decide +kernel
    exact exact_ (name,p)

/-- Raw tokens from a substitution obey the same precedence as lexed source. -/
theorem power_priority (name : String) : power name = priority name := by
  by_cases inside : 0 < priority name
  · have all : ∀ p ∈ precedences, power p.1 = p.2 := by decide +kernel
    exact all _ (priority_mem inside)
  have zero : priority name = 0 := Nat.eq_zero_of_not_pos inside
  unfold power
  split
  · exact zero.symm
  split <;> first | exact zero.symm | (split <;> first | exact zero.symm | decide +kernel)

def Infix.comparison (p : Nat) : Bool := p == 4

end ViveProofs.Parser
