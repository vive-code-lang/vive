-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Transactions.Checks

/-!
# Access and accounting through a sequence of native effects

Every submission delivered by the transport contributes exactly
one application. Receipt calls contribute their literal action in
invocation order. No two accesses to the transaction globals can
come from opposing children of the same parallel ancestor.
-/
namespace Vive.C.Service.Body.Scheduling.Transactions

open Vive.Runtime.Service (RunOptions)

inductive Ledger (writers : List String) (cfg : RunOptions) : Snapshot → List Mark → Snapshot → Prop where
  | done (ok : Coherent v) : Ledger writers cfg v [] v
  | next (ok : Coherent e.before) (uses : Held writers e)
      (fresh : e.receipt.isSome → e.before.receipt = none)
      (rest : Ledger writers cfg (e.after cfg) es t) : Ledger writers cfg e.before (e::es) t

private theorem increased {e : Mark} (ok : Coherent e.before) :
    (e.after cfg).applied.toNat = e.before.applied.toNat + if e.delivered cfg then 1 else 0 := by
  cases h : e.delivered cfg
  · simp [Mark.after,h]
  · have small := ok.1
    have bound : e.before.applied.toNat + 1 < 2^32 := by omega
    simp [Mark.after,h,UInt32.toNat_add,Nat.mod_eq_of_lt bound]

private theorem appended {e : Mark} (ok : e.receipt.isSome → e.before.receipt = none) :
    (e.after cfg).receipt.toList = e.before.receipt.toList ++ e.receipt.toList := by
  cases arg : e.receipt with
  | none => simp [Mark.after,Option.orElse,arg]
  | some item =>
    have start_ := ok (by simp [arg])
    simp [Mark.after,Option.orElse,arg,start_]

def applied (es : List Mark) (cfg : RunOptions) := es.countP (·.delivered cfg)

namespace Ledger
variable (ok : Ledger writers cfg s es t)
include ok

theorem valid : Coherent t := by
  induction ok <;> assumption

theorem holder (mem : event ∈ es) : Held writers event := by
  induction ok with
  | done => contradiction
  | next _ owns _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact owns
    · exact ih later

theorem separated (a : x ∈ es) (b : y ∈ es) (uses : x.touches) (also : y.touches)
    (l : (site,lane) ∈ x.arms) (r : (site,peer) ∈ y.arms) : lane = peer :=
  same_arm (ok.holder a) (ok.holder b) uses also l r

theorem counted : t.applied.toNat = s.applied.toNat + applied es cfg := by
  induction ok with
  | done => rfl
  | @next e es z before _ _ _ ih =>
    rw [ih,increased before]
    cases h : e.delivered cfg <;> simp [applied,h,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem receipts : t.receipt.toList = s.receipt.toList ++ es.filterMap Mark.receipt := by
  induction ok with
  | done => simp
  | @next e es z _ _ fresh _ ih =>
    rw [ih,appended fresh,List.append_assoc,List.filterMap_cons]
    cases e.receipt <;> rfl

theorem once : applied es cfg ≤ 1 ∧ (es.filterMap Mark.receipt).length ≤ 1 := by
  have total := ok.counted
  have room := ok.valid.1
  have amounts := congrArg List.length ok.receipts
  have size : t.receipt.toList.length ≤ 1 := by cases t.receipt <;> simp
  simp only [List.length_append] at amounts
  omega

end Ledger

theorem Ledger.retired (ok : Ledger ws cfg {} es t) (done_ : t.receipt = some value) :
    (value = "abort" ∧ applied es cfg = 0) ∨ (value = "finish" ∧ applied es cfg = 1) := by
  have out := ok.valid.2 (by simp [done_])
  rw [done_] at out
  have amount : applied es cfg = t.applied.toNat := by simpa using ok.counted.symm
  rw [amount]
  by_cases empty : t.applied = 0
  · left
    simp [empty] at out ⊢
    exact out
  · right
    have full : t.applied.toNat ≠ 0 := fun h => empty (UInt32.toNat_inj.mp h)
    have max_ := ok.valid.1
    exact ⟨by simpa [empty] using out,by omega⟩

end Vive.C.Service.Body.Scheduling.Transactions
