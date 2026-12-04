-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inline.Rounds
import ViveProofs.Cost.Inline.Trace

/-! A budget for the compiler’s complete inline-order fallback. Repeated visits are charged against unresolved syntactic references. The pending and suspended indices occupy at most one slot per input row. -/
namespace ViveProofs.Cost.Inline

open Vive.Core Vive.Core.Check.Inline

open Worklist (weight weight_append)

theorem Trace.charged (trace_ : Trace rows s path out) (ok : Blocked rows s.known s.waiting) (fee) :
    weight fee (attempts path) + credit rows fee out ≤ credit rows fee s := by
  induction trace_ with
  | stop => simp [attempts]
  | @level s rest out _ _ ih =>
    have ⟨valid,spend⟩ := paid fee ok
    have later := ih valid
    change credit rows fee (next rows s) + _ ≤ _ at spend
    change weight fee (s.pending.toList ++ attempts rest) + _ ≤ _
    rw [weight_append]
    omega

private theorem Trace.blocked (r : Trace rows s path out) (ok : Blocked rows s.known s.waiting) :
    ∀ q ∈ path++[out], Blocked rows q.known q.waiting := by
  induction r with
  | stop => simpa
  | level _ _ ih => exact List.forall_mem_cons.mpr ⟨ok,ih (paid (fun _=>1) ok).1⟩

/-- Count each stored index in the pending array and the actual waiting lists. -/
def slots {n} (s : State n) :=
  s.pending.size + weight (fun name=>(s.waiting.getD name []).length) s.waiting.keys

private theorem slots_le {rows : Array Record} {s : State rows.size} (h : Blocked rows s.known s.waiting) :
    slots s ≤ mass rows s := by
  unfold slots mass debt
  simp only [Worklist.weight_one]
  apply Nat.add_le_add_left
  have nd : s.waiting.keys.Nodup := by simpa only [List.Nodup,beq_eq_false_iff_ne] using s.waiting.distinct_keys
  apply Worklist.within nd
  intro k _ has
  cases e : s.waiting.getD k []
  · simp [e] at has
  rename_i head rest
  exact mentioned rows head (h k head (by rw [e]; exact List.mem_cons_self)).2

private theorem initial_rows (rows : Array Record) :
    (initial rows.size).pending.toList.map (fun i=>rows[i]) = rows.toList := by
  simp only [initial,Array.toList_ofFn]
  apply List.ext_getElem (by simp)
  intro i h h'
  simp

def effort (rs : List Record) (fee : Record → Nat) := weight (fun r=>fee r * ((deps r).length+1)) rs

private theorem initial_credit (rows : Array Record) (fee : Record → Nat) :
    credit rows (fun i=>fee rows[i]) (initial rows.size) = effort rows.toList fee := by
  let val := fun i : Fin rows.size=>rows[i]
  let cost := fun r : Record=>fee r * ((deps r).length+1)
  have eq_ : price rows (fee ∘ val) {} = cost ∘ val := funext (initial_price rows (fee ∘ val))
  change weight (price rows (fee ∘ val) {}) _ + debt rows _ {} = weight cost rows.toList
  rw [debt_empty,Nat.add_zero,eq_]
  unfold weight
  rw [←List.map_map,initial_rows]

def edges (rs : List Record) := weight (fun r=>(deps r).length) rs

private theorem effort_unit (rs : List Record) : effort rs (fun _=>1) = rs.length + edges rs := by
  unfold effort edges
  simp only [Nat.one_mul]
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.length_cons,Worklist.weight_cons,ih,Nat.one_mul];omega

structure Budget (rs : List Record) (path : List (State rs.toArray.size)) (out : State rs.toArray.size) : Prop where
  trace_ : Trace rs.toArray (initial rs.toArray.size) path out
  result : levels rs = report rs out
  reads : (attempts path).length ≤ rs.length + edges rs
  weighted : ∀ fee, weight (fun i=>fee rs.toArray[i]) (attempts path) ≤ effort rs fee
  emissions : Inline.emissions rs.toArray path ≤ rs.length
  rounds : path.length ≤ rs.length
  stored : ∀ s ∈ path++[out], slots s ≤ rs.length

/-- The complete fallback pass inspects at most N+E records, where
    N is the number of input records and E counts nominal references
    in their field types. Each failed attempt registers one missing
    prerequisite and the provider that wakes it pays for the retry.
    The bound holds even when the declaration input is invalid. -/
theorem budget (rs : List Record) : ∃ path out, Budget rs path out := by
  let rows := rs.toArray
  let init := initial rows.size
  obtain ⟨path,r⟩ := terminates rows init
  have bound : mass rows init = rs.length := by simp [mass,rows,init,initial]
  have ⟨sent,depth,stored⟩ := bound ▸ r.space
  have valid : Blocked rows init.known init.waiting := by simp [Blocked,init,initial]
  have weighted (fee : Record → Nat) : weight (fun i=>fee rows[i]) (attempts path) ≤ effort rs fee := by
    have h := r.charged valid (fun i=>fee rows[i])
    rw [initial_credit] at h
    have eq_ : rows.toList = rs := rfl
    rw [eq_] at h
    omega
  have reads := weighted (fun _=>1)
  rw [effort_unit,Worklist.weight_one] at reads
  refine ⟨_,_,r,r.levels,reads,weighted,Nat.le_trans (Nat.le_add_right ..) sent,depth,?_⟩
  intro s h
  apply Nat.le_trans (slots_le (r.blocked valid s h))
  rcases List.mem_append.mp h with m|last
  · exact stored _ m
  rw [List.mem_singleton.mp last]
  exact Nat.le_trans (Nat.le_add_left ..) sent

end ViveProofs.Cost.Inline
