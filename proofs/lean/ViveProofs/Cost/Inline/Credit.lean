-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inline.Reasons

/-! Across a new provider insertion, future work decreases. Waking a row spends a previously counted missing dependency and grants one new attempt for that row. -/
namespace ViveProofs.Cost.Inline

open Vive.Core Vive.Core.Check.Inline

open Worklist (weight weight_append)

private def count (xs : List String) (known : Known) := weight (fun n => if known.contains n then 0 else 1) xs

private theorem cons_count (x xs known) :
    count (x::xs) known = (if known.contains x then 0 else 1) + count xs known := rfl

private theorem empty_count (xs) : count xs {} = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [cons_count,ih,Nat.add_comm]

private theorem monotone (xs : List String) (known : Known) (n flags) : count xs (known.insert n flags) ≤ count xs known := by
  apply weight_mono
  intro x _
  cases h : known.contains x <;> by_cases e : n = x <;> simp [Std.HashMap.contains_insert,e,h]

private theorem fewer (xs : List String) (known : Known) (n flags) (m : n ∈ xs) (off : known.contains n = false) :
    count xs (known.insert n flags) < count xs known := by
  induction xs with
  | nil => cases m
  | cons x xs ih =>
    rw [cons_count,cons_count]
    by_cases e : n = x
    · subst x
      have le := monotone xs known n flags
      simp [off]
      omega
    have ih := ih ((List.mem_cons.mp m).resolve_left e)
    cases h : known.contains x <;> simp [Std.HashMap.contains_insert,e,h] <;> omega

/-- A row has one potential retry per unknown syntactic dependency.
    Its current attempt is charged only when the row is actually queued. -/
def reserve (rows : Array Record) (fee : Fin rows.size → Nat) (known : Known) (i : Fin rows.size) :=
  fee i * count (deps rows[i]) known

def price (rows : Array Record) (fee : Fin rows.size → Nat) (known : Known) (i : Fin rows.size) :=
  fee i + reserve rows fee known i

theorem initial_price (rows : Array Record) (fee) (i : Fin rows.size) :
    price rows fee {} i = fee i * ((deps rows[i]).length + 1) := by
  simp [price,reserve,empty_count,Nat.mul_add,Nat.add_comm]

def credit (rows : Array Record) (fee : Fin rows.size → Nat) (s : State rows.size) :=
  weight (price rows fee s.known) s.pending.toList + debt rows (reserve rows fee s.known) s.waiting

private theorem reserved {rows : Array Record} (known : Known) (name flags) (i : Fin rows.size) (fee) :
    reserve rows fee (known.insert name flags) i ≤ reserve rows fee known i :=
  Nat.mul_le_mul_left _ (monotone ..)

private theorem released (ok : Blocked rows known w) (m : i ∈ w.getD name []) (flags) (fee) :
    price rows fee (known.insert name flags) i ≤ reserve rows fee known i := by
  obtain ⟨missing,needs⟩ := ok _ _ m
  have h := Nat.mul_le_mul_left (fee i) (fewer _ known name flags needs missing)
  simpa [price,reserve,Nat.mul_add,Nat.add_comm] using h

theorem delivery (rows : Array Record) (fee) (s : State rows.size) (ok : Blocked rows s.known s.waiting)
    (item : Fin rows.size × List Bool) : credit rows fee (wake rows s item) ≤ credit rows fee s := by
  let name := rows[item.1].name
  let flags := item.2
  let prior := s.known
  let later := s.known.insert name flags
  let w := s.waiting
  let waiting := w.getD name []
  have reserve_ : ∀ i, reserve rows fee later i ≤ reserve rows fee prior i := fun i=>reserved _ _ _ _ _
  have old : weight (price rows fee later) s.pending.toList ≤ weight (price rows fee prior) s.pending.toList :=
    weight_mono fun i _ => Nat.add_le_add_left (reserve_ i) _
  have resume : weight (price rows fee later) waiting ≤ weight (reserve rows fee prior) waiting :=
    weight_mono fun i m => released ok m _ _
  have left := debt_le (ws:=w.erase name) reserve_
  have drop : debt rows (reserve rows fee prior) (w.erase name) + weight (reserve rows fee prior) waiting = debt rows (reserve rows fee prior) w :=
    debt_wake rows _ w item.1
  change weight (price rows fee later) (s.pending ++ waiting).toList + debt rows (reserve rows fee later) (w.erase name) ≤
    weight (price rows fee prior) s.pending.toList + debt rows (reserve rows fee prior) w
  rw [Array.toList_appendList,weight_append]
  omega

end ViveProofs.Cost.Inline
