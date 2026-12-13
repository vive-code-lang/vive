-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Capacity
import Vive.Core.Reference.Library.WordMap.Rehash.Outcome
import Vive.Core.Reference.Library.Adapter.Proof

/-! S-LIBRARY-032/034. An existing key consumes no new capacity. Insert
    and copy-or-insert keep its value. Put replaces it. A fresh key needs one more
    usable slot, with a staged resize only when the backing is full. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Write

inductive Operation where | insert | upsert | copyOrInsert | tryInsert
  deriving DecidableEq, Repr

structure Request where
  table : Table
  valid : table.Valid
  read : Pair → Value
  key : UInt64
  value : UInt64
  policy : RunPolicy
  mem : Memory

namespace Request

def item (r : Request) : Pair := ⟨r.key,r.value⟩
def found (r : Request) := (r.table.get r.key).isSome
def spare (r : Request) := decide (r.table.len < r.table.capacity)
def needed (r : Request) := r.table.len + 1
def chosen (r : Request) := Capacity.choose r.table.width r.needed
def planned (r : Request) := if r.found then some r.table.width else r.chosen
def allocation (r : Request) := Rehash.attempt r.table r.planned r.policy r.mem
def writes (r : Request) (q : Operation) := r.allocation.ok && (!r.found || q == .upsert)
def written (r : Request) := r.allocation.table.add r.item
def final (r : Request) (q : Operation) := if r.writes q then r.written else r.allocation.table

def inserted (r : Request) := r.allocation.ok && !r.found
def old (r : Request) := (r.table.get r.key).getD 0
def payload (r : Request) : Operation → UInt64
  | .insert | .tryInsert => if r.inserted then 1 else 0
  | .upsert => 0
  | .copyOrInsert => if r.inserted then r.value else r.old
/-- The copy-or-insert worker snapshots a word. A transfer can instead
    store any value named by the logical pair. -/
def contents (r : Request) (q : Operation) := if q=.copyOrInsert then wordValue else r.read
def proposal (r : Request) (q : Operation) := r.contents q r.item
def resident (r : Request) (q : Operation) := r.contents q ⟨r.key,r.old⟩
def args (r : Request) (q : Operation) := #[some (r.table.owner (r.contents q)),word r.key,some (r.proposal q),none,none]
def output (r : Request) (q : Operation) :=
  #[some ((r.final q).owner (r.contents q)),word r.key,some (r.proposal q),word (if r.allocation.ok then 0 else 1),word (r.payload q)]
def after (r : Request) (q : Operation) :=
  if r.found then match q with
    | .insert => release (r.proposal q) r.mem
    | .upsert => release (r.resident q) r.mem
    | _ => r.mem
  else r.allocation.mem

theorem need_fit (r : Request) : r.needed < 2^64 := by
  have := r.table.len_le
  have bound := Capacity.top r.valid.layout
  unfold needed Capacity.largest at *
  omega

theorem legal (r : Request) : Rehash.Legal r.table r.planned := by
  intro n opt
  unfold planned at opt
  split at opt
  · cases opt; exact ⟨r.valid.layout,r.valid.load⟩
  · obtain ⟨⟨lay,_,fits⟩,_⟩ := (Capacity.selected ..).mp opt
    exact ⟨lay,Nat.le_trans (Nat.le_succ _) fits⟩

theorem local_ (r : Request) (here : r.found ∨ r.spare) :
    r.allocation = ⟨true,r.table,r.mem⟩ := by
  have picked : r.planned = some r.table.width := by
    unfold planned
    split
    · rfl
    · rcases here with found | spare
      · contradiction
      · exact Capacity.sufficient r.valid.layout (of_decide_eq_true spare)
  simp [allocation,picked,Rehash.attempt,Rehash.kept]

theorem prepared (r : Request) : r.allocation.table.Valid ∧ r.allocation.table.len = r.table.len ∧
    ∀ k, r.allocation.table.get k = r.table.get k := Rehash.equivalent r.valid r.legal

theorem accepts (r : Request) (ok : r.allocation.ok) : r.allocation.table.Accepts r.item := by
  by_cases found : r.found
  · left; change (r.allocation.table.get r.key).isSome; rw [r.prepared.2.2]; exact found
  · right
    obtain ⟨n,pick,exact_⟩ := Rehash.accepted r.valid r.legal ok
    rw [planned,if_neg found] at pick
    obtain ⟨⟨_,_,fits⟩,_⟩ := (Capacity.selected ..).mp pick
    have cap : r.allocation.table.width = n := exact_.layout
    rw [r.prepared.2.1,Table.capacity,cap]
    exact fits

theorem before (r : Request) (hit : r.found) :
    r.final .insert = r.table ∧ r.final .upsert = r.table.add r.item ∧ r.allocation.mem = r.mem := by
  simp [final,written,writes,hit,r.local_ (.inl hit)]

theorem denied (r : Request) (q : Operation) (fail : r.allocation.ok = false) : r.final q = r.table := by
  simp only [final,writes,fail,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  exact Rehash.unchanged fail

theorem stored (r : Request) (q : Operation) (k : UInt64) :
    (r.final q).get k = if r.writes q ∧ k = r.key then some r.value else r.table.get k := by
  by_cases put : r.writes q
  · have good := r.accepts (Bool.and_eq_true_iff.mp put).1
    rw [final,if_pos put,written,r.prepared.1.updated good,r.prepared.2.2]
    simp [put,item]
  · rw [final,if_neg put,r.prepared.2.2]
    simp [put]

theorem size (r : Request) (q : Operation) :
    (r.final q).len = r.table.len + if r.inserted then 1 else 0 := by
  by_cases put : r.writes q
  · have ok := (Bool.and_eq_true_iff.mp put).1
    have good := r.accepts ok
    rw [final,if_pos put,written,r.prepared.1.count good.nz,r.prepared.2.2,r.prepared.2.1]
    change r.table.len + (if r.found then 0 else 1) = _
    unfold inserted
    rw [ok]
    cases r.found <;> rfl
  · have same : r.inserted = false := by
      unfold writes at put
      unfold inserted
      cases a : r.allocation.ok <;> cases f : r.found <;> simp_all
    simp [final,put,same,r.prepared.2.1]

@[simp] theorem final_width (r : Request) (q : Operation) : (r.final q).width = r.allocation.table.width := by
  unfold final written
  split <;> simp

theorem selected (r : Request) (ok : r.allocation.ok) :
    (r.final .copyOrInsert).get r.key = some (r.payload .copyOrInsert) := by
  rw [stored]
  cases h : r.table.get r.key <;> simp [writes,inserted,found,payload,old,h,ok]

structure Guarantee (r : Request) (q : Operation) : Prop where
  valid : (r.final q).Valid
  count : (r.final q).len = r.table.len + if r.inserted then 1 else 0
  lookup : ∀ k, (r.final q).get k = if r.writes q ∧ k = r.key then some r.value else r.table.get k
  refusal : r.allocation.ok = false ↔ Rehash.refusal r.table r.planned r.policy r.mem
  retained : r.allocation.ok = false → r.final q = r.table
  inPlace : r.found ∨ r.spare → r.allocation.ok ∧ (r.final q).width = r.table.width ∧ r.allocation.mem = r.mem

theorem guarantee (r : Request) (q : Operation) : Guarantee r q := by
  refine ⟨?_,r.size q,r.stored q,Rehash.refuses ..,r.denied q,fun h => by simp [r.local_ h]⟩
  unfold final
  split
  · rename_i put
    exact r.prepared.1.add (r.accepts (Bool.and_eq_true_iff.mp put).1)
  · exact r.prepared.1

end Request

end Write

end Vive.Core.Reference.Library.WordMap
