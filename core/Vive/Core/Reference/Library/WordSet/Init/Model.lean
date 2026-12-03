-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Growth.Least
import Vive.Core.Reference.Library.WordSet.Alloc.Reader
import Vive.Core.Reference.Library.WordSet.Growth.Reader

/-! A fresh set owns the minimum legal sparse capacity and
    its corresponding directory. Reserve values exceeding the
    largest legal capacity refuse before any allocation. -/
namespace Vive.Core.Reference.Library.WordSet.Init

open Adapter
structure Request where
  need : UInt64
  policy : RunPolicy
  mem : Memory
namespace Request
def plan (r : Request) : Growth.Input := ⟨0,Nat.zero_le _,r.need,r.policy,r.mem⟩
def choice (r : Request) := r.plan.width
def cap (r : Request) := r.choice.value
theorem bound (r : Request) : r.cap≤limit := (Growth.suits 0 r.need.toNat (Nat.zero_le _)).2.1
def alloc (r : Request) : Alloc.Input := ⟨r.cap,r.bound,r.mem,r.policy⟩
def ok (r : Request) := r.choice.ok && Alloc.ok r.alloc
def table (r : Request) := Alloc.table r.alloc
def final (r : Request) := if r.choice.ok then Alloc.final r.alloc else r.mem
def value (r : Request) := if r.ok then Value.record [.word 0,r.table.owner] else Value.record [.word 1,.word 0]
def args (r : Request) := #[word r.need,none]
def output (r : Request) := #[word r.need,some r.value]

theorem enough (r : Request) (ok : r.ok) :
    r.table.Valid ∧ r.table.items=[] ∧ Growth.legal r.cap ∧ r.need.toNat ≤ r.cap ∧
    (∀ c, Growth.legal c → c≤limit → r.need.toNat≤c → r.cap≤c) := by
  have h : (Growth.choose 0 r.need.toNat).ok := (Bool.and_eq_true_iff.mp ok).1
  have v := (Growth.suits 0 r.need.toNat (Nat.zero_le _)).2.2
  rw [if_pos h] at v
  exact ⟨Alloc.valid _,rfl,Growth.allowed 0 _ (.inl rfl),v,
        fun c l fit le => (Growth.least 0 _ c (.inl rfl) l (Nat.zero_le _) fit le).2⟩
theorem large (r : Request) (n : 2^62<r.need.toNat) : r.ok=false ∧ r.final=r.mem := by
  have no : r.choice.ok=false := Bool.eq_false_iff.mpr (mt (Growth.possible_init _).mp (Nat.not_le.mpr n))
  simp [ok,final,no]
theorem held (r : Request) : r.final.held=r.mem.held+(if r.ok then 4*r.cap else 0) := by
  unfold ok final
  cases r.choice.ok
  · rfl
  · exact Alloc.held _
end Request
def spec (x : Request) : Call := ⟨x.args,x.mem,x.policy,0,true,x.output,x.final⟩

end Vive.Core.Reference.Library.WordSet.Init
