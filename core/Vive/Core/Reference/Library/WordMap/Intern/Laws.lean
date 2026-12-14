-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Intern.Read

namespace Vive.Core.Reference.Library.WordMap.Intern
open Write
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

/-- The position of a key in the encounter order is its unique live ID. -/
structure Order (t : Table K) (keys : Array K) : Prop where
  count : keys.size=t.len
  lookup : ∀ k v, t.get k=some v ↔ keys[v.toNat]?=some k

omit [KeyForm K] [QueryKey K] in
theorem empty (n : Nat) : Order (Table.blank n K) #[] := by
  constructor <;>simp

theorem returns (r : Request K) (id_ : numbering r) (ok : r.allocation.ok) :
    let n := (r.table.get r.key).getD r.table.len.toUInt64
    (r.final .copyOrInsert).get r.key=some n ∧ r.payload .copyOrInsert=.word n := by
  dsimp only
  have bound := r.selected ok
  have hit : (r.final .copyOrInsert).get r.key=some ((r.table.get r.key).getD r.table.len.toUInt64) := by
    rw [r.stored]
    cases eq : r.table.get r.key <;>simp [Request.writes,ok,Request.found,eq,id_.2,
      show (Operation.copyOrInsert==.upsert)=false by decide]
  rw [hit,id_.1] at bound
  exact ⟨hit,Option.some.inj bound.symm⟩

theorem records (r : Request K) (h : numbering r) (seen : Order r.table keys) :
    Order (r.final .copyOrInsert) (if r.inserted then keys.push r.key else keys) := by
  have write : r.writes .copyOrInsert=r.inserted := by
    simp [Request.writes,Request.inserted,show (Operation.copyOrInsert==Operation.upsert)=false by decide]
  by_cases fresh : r.inserted
  · rw [if_pos fresh]
    have vacant : r.table.get r.key=none := by
      unfold Request.inserted Request.found at fresh
      cases ht : r.table.get r.key <;>simp_all
    have label : r.value.toNat=keys.size := by
      rw [h.2,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.lt_succ_self _) r.need_fit),seen.count]
    constructor
    · rw [Array.size_push,r.size,if_pos fresh,seen.count]
    intro k v
    have eq := seen.lookup k v
    rw [r.stored,write,Array.getElem?_push]
    by_cases same : k=r.key
    · subst k
      have absent : keys[v.toNat]?≠some r.key := by intro hit;have := eq.mpr hit;rw [vacant] at this;contradiction
      by_cases i : v.toNat=keys.size
      · have id_ := UInt64.toNat_inj.mp (label.trans i.symm)
        simp [fresh,i,id_]
      · have ne : r.value≠v := fun a => i (a ▸ label)
        simp [fresh,i,ne,absent]
    · by_cases i : v.toNat=keys.size
      · have missing : keys[v.toNat]?=none := by simp [i]
        rw [missing] at eq
        simp [same,Ne.symm same,i,eq]
      · simp [same,i,eq]
  · rw [if_neg fresh]
    constructor
    · simp [r.size,fresh,seen.count]
    · intro k v;rw [r.stored,write,if_neg (fun yes => fresh yes.1)];exact seen.lookup k v

end Vive.Core.Reference.Library.WordMap.Intern
