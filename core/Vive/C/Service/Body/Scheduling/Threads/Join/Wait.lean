-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Join.Process

/-!
# Bounding consecutive join requests between worker effects

Each wait consumes an unused site of the finite scope tree.
Consequently join issuance alone cannot produce an infinite
execution. This bound counts calls, independent of OS latency.
-/
namespace Vive.C.Service.Body.Scheduling.Threads.Join

def remaining (b : Book) (p : Path) := if (b p).waiting.isSome then 0 else 1

def count (b : Book) : List Path → Nat
  | [] => 0
  | p::ps => remaining b p + count b ps

theorem count_le : count b ps ≤ ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [count,remaining,List.length_cons]
    split <;> omega

theorem spent : remaining (request b p h) p = 0 := by simp [remaining,request,Slot.invoke]

theorem elsewhere (other : q ≠ p) : remaining (request b p h) q = remaining b q := by simp [remaining,request,other]

theorem reduced : count (request b p h) ps ≤ count b ps := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [count]
    by_cases same : x = p
    · subst x
      rw [spent]
      omega
    · rw [elsewhere same]
      omega

theorem fewer (fresh : (b p).waiting = none) (mem : p ∈ ps) : count (request b p h) ps < count b ps := by
  induction ps with
  | nil => contradiction
  | cons x xs ih =>
    by_cases same : x = p
    · subst x
      have same := reduced (b := b) (p := p) (h := h) (ps := xs)
      have avail : remaining b p = 1 := by simp [remaining,fresh]
      rw [count,count,spent,avail]
      omega
    · have more := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm same))
      rw [count,count,elsewhere same]
      omega

inductive Requests (s : State) : Nat → Book → Book → Prop
  | none : Requests s 0 b b
  | next {b : Book} (ready : CanCall (atPath s p) h) (fresh : (b p).waiting = none)
      (tail : Requests s n (request b p h) z) : Requests s (n+1) b z

theorem Requests.counted (run : Requests s n b z) : n ≤ count b (paths s.1) := by
  induction run with
  | none => exact Nat.zero_le _
  | next ready fresh _ ih =>
    obtain ⟨_,at_,_⟩ := Option.map_eq_some'.mp ready.owner
    obtain ⟨_,_,_,present,_⟩ := site at_
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (fewer fresh (includes present)))

theorem Requests.finite (run : Requests s n b z) : n ≤ (paths s.1).length := Nat.le_trans run.counted count_le

end Vive.C.Service.Body.Scheduling.Threads.Join
