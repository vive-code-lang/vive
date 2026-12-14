-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapDisjoint.Model

/-! One visit consumes a matched ticket and replacement. Later
    tickets still refer to vacant buckets and keep their positions. -/
namespace Vive.Core.Reference.Library.MapDisjoint.Batch
open Sparse.Occupancy
variable {x : Batch} {i j : Nat} {t u : Ticket} {v : Value}

theorem occupancy (xs : Array (Option α)) : total xs ≤ xs.size := by
  simpa [total] using List.length_filterMap_le id xs.toList

theorem bound {xs : Array (Option α)} (h : xs[i]?.join = some a) : i < xs.size :=
  (Array.getElem?_eq_some_iff.mp (inside h)).1

theorem aligned_iff : x.aligned = true ↔ total x.keys = total x.values ∧ ∀ i < x.keys.size, x.available i := by
  simp [aligned, List.all_eq_true]

theorem supplied (h : x.aligned) (e : x.ticket i = some t) : ∃ v, x.replacement i = some v := by
  have hit := (aligned_iff.mp h).2 i (bound e)
  simpa [available,e,Option.isSome_iff_exists] using hit

@[simp] theorem width : (x.install i t v).keys.size = x.keys.size := by
  simp [install,Array.set!_eq_setIfInBounds]

theorem taken (lt : i<x.keys.size) : (x.install i t v).ticket i = none := by
  simp [install,ticket,Array.set!_eq_setIfInBounds,lt]

theorem kept (h : i≠j) : (x.install i t v).ticket j=x.ticket j ∧
    (x.install i t v).replacement j=x.replacement j := by
  simp [install,ticket,replacement,Array.set!_eq_setIfInBounds,h]

theorem unchanged (h : t.pos.toNat≠j) : (x.install i t v).cells[j]?=x.cells[j]? := by
  simp [install,Array.set!_eq_setIfInBounds,h]

theorem Valid.apart (ok : x.Valid) (a : x.ticket i=some t) (b : x.ticket j=some u)
    (h : i≠j) : t.pos.toNat≠u.pos.toNat :=
  fun eq => h (ok.distinct i j t u a b (UInt64.toNat_inj.mp eq))

theorem remaining (hit : x.ticket i=some t) (later : (x.install i t v).ticket j=some u) :
    i≠j ∧ x.ticket j=some u := by
  by_cases e : i=j
  · subst j;rw [taken (bound hit)] at later;contradiction
  exact ⟨e,((kept e).1).symm.trans later⟩

theorem Valid.install (ok : x.Valid) (hit : x.ticket i=some t) : (x.install i t v).Valid where
  keysFit := by rw [width];exact ok.keysFit
  valuesFit := by simpa [Batch.install,Array.set!_eq_setIfInBounds] using ok.valuesFit
  vacancy j u h := by
    obtain ⟨ne,b⟩ := remaining hit h
    rw [unchanged (ok.apart hit b ne),ok.vacancy j u b]
  distinct _ _ _ _ a b := ok.distinct _ _ _ _ (remaining hit a).2 (remaining hit b).2

structure Ready (x : Batch) (i : Nat) : Prop where
  valid : x.Valid
  aligned : x.aligned
  consumed : ∀ j < i, x.ticket j = none

theorem Ready.install (s : x.Ready i) (a : x.ticket i=some t) (b : x.replacement i=some v) :
    (x.install i t v).Ready (i+1) where
  valid := s.valid.install a
  aligned := by
    obtain ⟨eq,all_⟩ := aligned_iff.mp s.aligned
    apply aligned_iff.mpr
    constructor
    · have left := remove (inside a)
      have right := remove (inside b)
      change total (x.keys.set! i none)=total (x.values.set! i none)
      omega
    · intro j lt
      rw [width] at lt
      by_cases same : i=j
      · subst j;simp [available,taken lt]
      · simp only [available,(kept same).1,(kept same).2]
        exact all_ j lt
  consumed j lt := by
    by_cases same : i=j
    · subst j;exact taken (bound a)
    · rw [(kept same).1,s.consumed j (by omega)]

theorem Ready.skip (s : x.Ready i) (h : x.ticket i=none) : x.Ready (i+1) :=
  ⟨s.valid,s.aligned,fun j le => by
    by_cases same : j=i
    · simpa [same] using h
    exact s.consumed j (by omega)⟩

theorem Ready.empty (s : x.Ready x.keys.size) : total x.keys=0 ∧ total x.values=0 := by
  have all_ : x.keys=Array.replicate x.keys.size none := by
    apply Array.ext
    · simp
    intro j h _
    simpa [ticket,getElem?_pos x.keys j h] using s.consumed j h
  have no : total x.keys=0 := by rw [all_];simp [total]
  exact ⟨no,(aligned_iff.mp s.aligned).1.symm.trans no⟩

end Vive.Core.Reference.Library.MapDisjoint.Batch
