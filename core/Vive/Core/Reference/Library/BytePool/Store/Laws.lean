-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Store.Model

/-! The resulting table is a valid input to the next ordinal lookup.
    A put changes the payload at the selected ordinal only. -/
namespace Vive.Core.Reference.Library.BytePool.Store
open Index
variable (k : Kind) (x : Input)

theorem size : (rows k x).entries.size=x.table.len := by
  unfold rows
  split
  · change (x.rows.entries.setIfInBounds _ _).size=x.table.len
    rw [Array.size_setIfInBounds,x.sized]
  · exact x.sized.symm

theorem backed : (rows k x).valid := by
  have previous := x.validPool
  unfold rows;split
  · refine ⟨⟨?_,previous.1.2⟩,previous.2⟩
    have n := previous.1.1
    change ((x.rows.entries.setIfInBounds _ _).map Entry.record).size ≤ x.rows.rowCap
    simpa [Pool.entries_,Collection.Capacity.State.len] using n
  · exact previous

theorem entry {i : UInt64} {e : Entry} (live : x.rows.entries[i.toNat]?=some e) (within : e.within x.rows) :
    ∃ w, (rows k x).entries[i.toNat]?=some w ∧ w.within (rows k x) ∧ w.bytes (rows k x)=e.bytes x.rows ∧
      w.payload=if k=.put ∧ x.found ∧ x.ordinal=i then x.value else e.payload := by
  unfold rows
  by_cases put : k=.put ∧ x.found
  · rw [if_pos put]
    by_cases same : x.ordinal=i
    · subst i
      have old : (swap x).old=e := by
        change (x.rows.entries[x.ordinal.toNat]?).getD _=_
        rw [live];rfl
      have newRow : (swap x).updated={e with payload:=x.value} := by unfold Replace.Input.updated;rw [old];rfl
      refine ⟨{e with payload:=x.value},?_,within,rfl,?_⟩
      · change (x.rows.entries.setIfInBounds x.ordinal.toNat (swap x).updated)[x.ordinal.toNat]?=_
        rw [newRow,Array.getElem?_setIfInBounds_self_of_lt (Array.getElem?_eq_some_iff.mp live).1]
      · simp [put.1,put.2]
    · refine ⟨e,?_,within,rfl,by simp [same]⟩
      have ne : x.ordinal.toNat ≠ i.toNat := fun eq => same (UInt64.toNat_inj.mp eq)
      change (x.rows.entries.setIfInBounds x.ordinal.toNat (swap x).updated)[i.toNat]?=_
      simp [ne,live]
  · rw [if_neg put,if_neg (show ¬(k=.put ∧ x.found ∧ x.ordinal=i) from fun h=>put ⟨h.1,h.2.1⟩)]
    exact ⟨e,live,within,rfl,rfl⟩

def next (query : PackedKey.Query) : Index.Request where
  r:=query
  t:=x.table
  pool:=rows k x
  valid:=x.validTable
  stored i y found:=by
    obtain ⟨e,at_,valid,bytes⟩ := x.resident i y found
    obtain ⟨w,h,good,copy,_⟩ := entry k x at_ valid
    exact ⟨w,h,good,copy.trans bytes⟩

def prior (query : PackedKey.Query) : Index.Request := {x.toRequest with r:=query}

/-- A resident ordinal identifies exactly one full spelling. -/
theorem sameOrdinal (hit : x.found) (q : PackedKey.Query) :
    (prior x q).key=x.toRequest.key ↔ (prior x q).result=some x.ordinal := by
  constructor
  · intro eq
    change x.t.get (prior x q).key=_
    rw [eq];exact existing x hit
  · intro same
    obtain ⟨a,ha,_,bytes⟩ := x.toRequest.row (existing x hit)
    obtain ⟨b,hb,_,other⟩ := (prior x q).row same
    change x.pool.entries[x.ordinal.toNat]?=some a at ha
    change x.pool.entries[x.ordinal.toNat]?=some b at hb
    cases Option.some.inj (ha.symm.trans hb)
    exact Subtype.ext (other.symm.trans bytes)

private theorem read {r : Index.Request} {id : UInt64} {e : Entry} (hit : r.result=some id) (at_ : r.pool.entries[id.toNat]?=some e) :
    r.payload=some e.payload := by
  unfold Index.Request.payload;rw [hit]
  change r.pool.entries[id.toNat]?.map Entry.payload=_
  rw [at_];rfl

/-- After insertion or replacement, lookups compare the full spelling.
    Every other query returns the same payload, including on refusal. -/
theorem payload (query : PackedKey.Query) :
    (next k x query).payload =
      if (prior x query).key=x.toRequest.key ∧ (x.published ∨ k=.put ∧ x.found)
      then some x.value else (prior x query).payload := by
  let a := prior x query
  let b := next k x query
  change b.payload=if a.key=x.toRequest.key ∧ (x.published ∨ k=.put ∧ x.found) then some x.value else a.payload
  have binding : b.result=if x.published ∧ a.key=x.toRequest.key then some x.id_ else a.result := x.binding a.key
  by_cases first : x.published ∧ a.key=x.toRequest.key
  · rw [if_pos first] at binding
    rw [if_pos ⟨first.2,Or.inl first.1⟩]
    obtain ⟨found,within,_⟩ := x.fresh first.1
    obtain ⟨w,held,_,_,val⟩ := entry k x found within
    rw [read binding held,val]
    change some (if _ then x.value else x.value)=_
    rw [ite_self]
  · rw [if_neg first] at binding
    have test : a.key=x.toRequest.key ∧ (x.published ∨ k=.put ∧ x.found) ↔
        k=.put ∧ x.found ∧ a.result=some x.ordinal := by
      constructor
      · rintro ⟨eq,add|⟨put,hit⟩⟩
        · exact (first ⟨add,eq⟩).elim
        · exact ⟨put,hit,(sameOrdinal x hit query).mp eq⟩
      · rintro ⟨put,hit,eq⟩
        exact ⟨(sameOrdinal x hit query).mpr eq,Or.inr ⟨put,hit⟩⟩
    simp only [test]
    cases h : a.result with
    | none => simp [Index.Request.payload,binding,h]
    | some id =>
      obtain ⟨e,live,inside,_⟩ := a.row h
      change a.pool.entries[id.toNat]?=some e at live
      obtain ⟨held,room,_⟩ := x.retains live inside
      obtain ⟨w,out,_,_,val⟩ := entry k x held room
      rw [read (binding.trans h) out,read h live,val]
      simp only [Option.some.injEq,eq_comm (a:=id)]
      split <;>rfl

end Vive.Core.Reference.Library.BytePool.Store
