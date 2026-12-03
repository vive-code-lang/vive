-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Equations

/-! View eligibility belongs to the original parameter position. Once
    the source positions are related to the fresh prepared cells,
    discovery cannot lend another formal’s view eligibility to a hole. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

def mode (plans : Index) (a : Address) : Option ParamMode := do
  let row ← plans a.1
  let p ← row.inputs[a.2]?
  return p.2.2

def View (s : Schema) (ds : Array Decl) (a : Address) :=
  mode s.plans a = some .view ∧ ∃ d ∈ ds, d.name.text = a.1 ∧ ∃ fn, d.value = .function fn ∧
    Discovery.ViewHeader d fn ∧ ∃ b : a.2 < fn.params.size, fn.params[a.2].type = none

def Allowed (s : Schema) (ds : Array Decl) (a : Address) (t : Ty) :=
  Discovery.Copyable s.env t ∨ (View s ds a ∧ Discovery.Retained s.env t)

private theorem omitted_iff (fn : FunctionDecl) (sig : Signature) (i : Nat) :
    Discovery.OmittedView fn sig i ↔ ∃ j, ∃ l : j < fn.params.size, ∃ r : j < sig.params.size,
      fn.params[j].type = none ∧ sig.params[j].2.2 = .view ∧ sig.params[j].2.1 = i := by
  let ps := fn.params.toList.zip sig.params.toList
  have size (j) : j < ps.length ↔ j < fn.params.size ∧ j < sig.params.size := by simp [ps]; omega
  constructor
  · rintro ⟨pair, mem, info⟩
    obtain ⟨j, bound, rfl⟩ := List.getElem_of_mem mem
    obtain ⟨l, r⟩ := (size j).mp bound
    exact ⟨j, l, r, by simpa using info⟩
  · rintro ⟨j, l, r, info⟩
    have bound := (size j).mpr ⟨l, r⟩
    exact ⟨ps[j], List.getElem_mem bound, by simpa [ps] using info⟩

theorem mode_at (found : q.signatures[key]? = some sig) (i : Nat) :
    mode (index q) (key, i) = sig.params[i]?.map (·.2.2) := by
  simp [mode, index, found, layout, describe]
  cases sig.params[i]? <;> rfl

theorem view_iff (cat : Catalog q) (ref : reference q a = some i) (hole : raw q.store i = none) :
    Discovery.ViewInput q ds i ↔ View (schema q) ds a := by
  constructor
  · rintro ⟨d, mem, fn, sig, defn, header, sig_, omitted⟩
    obtain ⟨j, l, r, none, mode_, eq⟩ := (omitted_iff ..).mp omitted
    have value := reference_param sig_ j r
    rw [eq] at value
    have address := cat.unique ref value hole
    subst a
    refine ⟨?_, d, mem, rfl, fn, defn, header, l, none⟩
    change mode (index q) _ = _
    rw [mode_at sig_]
    simp [r, mode_]
  · obtain ⟨key, j⟩ := a
    rintro ⟨access, d, mem, eq, fn, defn, header, l, none⟩
    change mode (index q) (key, j) = _ at access
    change d.name.text = key at eq
    subst key
    obtain ⟨sig, found, _⟩ := Option.bind_eq_some.mp ref
    rw [mode_at found] at access
    obtain ⟨p, pos, md⟩ := Option.map_eq_some.mp access
    obtain ⟨r, rfl⟩ := Array.getElem?_eq_some_iff.mp pos
    have matched := Option.some.inj ((reference_param found j r).symm.trans ref)
    exact ⟨d, mem, fn, sig, defn, header, found, (omitted_iff ..).mpr ⟨j, l, r, none, md, matched⟩⟩

theorem allowed_iff (cat : Catalog q) (ref : reference q a = some i) (hole : raw q.store i = none) :
    Discovery.Permits q ds i t ↔ Allowed (schema q) ds a t := by
  unfold Discovery.Permits Allowed
  rw [view_iff cat ref hole]
  rfl

theorem raw_open (b : i < q.store.size) (hole : raw q.store i = none) : Discovery.OpenSlot q i := by
  have inside : i < q.store.forest.nodes.size := b
  exact ⟨inside, by simpa [raw, cell, inside] using hole⟩

theorem reference_iff (q : Problem) (a : Address) (ty : Option Ty) :
    slot (index q) a = some ty ↔ ∃ i, reference q a = some i ∧ raw q.store i = ty := by
  rw [slot_reference]
  exact Option.map_eq_some

end ViveProofs.Inference.Headers
