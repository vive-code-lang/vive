-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Records.Metadata

namespace ViveProofs.Packages.Records
open Vive.Core Vive.Compiler.Package
open Native.Layout (Required Resolved restrict)
open Vive.HostView.Schema (select uses_select select_select)
variable {base ts : List Ty}

private theorem used_select (ok : Resolved p ts) (s : Sufficient p.records ts keep) :
    Used (select p.records keep) ts n ↔ Used p.records ts n := by
  have same : Required (select p.records keep) ts = Required p.records ts :=
    funext fun _ => propext (Native.Layout.required_select ok s.names)
  unfold Used
  rw [same,uses_select (fun n path => s n (.inr path))]

private theorem repeated (ok : Resolved p ts) (s : Sufficient p.records ts keep) :
    recordsFor (restrict p keep) ts = recordsFor p ts := by
  rw [computed.mpr ⟨ok,rfl⟩,computed]
  obtain ⟨_,scan⟩ := Native.Layout.reachableTypes_iff.mpr ok
  refine ⟨Native.Layout.reachableTypes_iff.mp ⟨_,Native.Layout.types_select scan s.names⟩,?_⟩
  exact (select_select s (fun _ => used_select ok s)).symm

theorem layout_congr {p q : Checked} (h : p.records = q.records) : Native.Layout.make p ts = Native.Layout.make q ts := by
  cases p; cases q; cases h; rfl

theorem records_congr {p q : Checked} (h : p.records = q.records) : recordsFor p ts = recordsFor q ts := by
  unfold recordsFor
  rw [Native.reachableTypes_congr h,h]

/-- The projection supports future selections anchored at any type
    required by these bodies, including types discovered through fields. -/
structure Projection (p q : Checked) (ts : List Ty) : Prop where
  records : recordsFor q ts = recordsFor p ts
  types : Native.reachableTypes q ts = Native.reachableTypes p ts
  rejected (reason) : Native.Layout.make q ts = .error reason ↔ Native.Layout.make p ts = .error reason
  build (l) : Native.Layout.make p ts = .ok l → ∃ r, Native.Layout.make q ts = .ok r ∧ Equivalent l r

theorem Projection.source (h : Projection p q ts) (ok : Native.Layout.make q ts = .ok r) :
    ∃ l, Native.Layout.make p ts = .ok l ∧ Equivalent l r := by
  cases full : Native.Layout.make p ts
  · have no := (h.rejected _).mpr full
    rw [ok] at no; cases no
  · obtain ⟨k,same,eq⟩ := h.build _ full
    cases Except.ok.inj (same.symm.trans ok)
    exact ⟨_,rfl,eq⟩

theorem projection {q : Checked} (read : recordsFor p base = .ok q.records)
    (covered : ∀ t ∈ ts, Required p.records base t) : Projection p q ts := by
  obtain ⟨org,rows⟩ := computed.mp read
  let keep := Used p.records base
  have suff : Sufficient p.records base keep := fun _ h => h
  have s := suff.sections covered
  have ok := org.part covered
  have eq : q.records = (restrict p keep).records := rows
  obtain ⟨order,ran⟩ := Native.Layout.reachableTypes_iff.mpr ok
  refine ⟨(records_congr eq).trans (repeated ok s),?_,?_,?_⟩
  · rw [Native.reachableTypes_congr eq,Native.Layout.types_select ran s.names,ran]
  · intro reason
    rw [layout_congr eq,Native.Layout.make_select ok s.names]
    cases Native.Layout.make p ts <;> simp [Except.map]
  · intro l h
    rw [layout_congr eq]
    exact assembled h s

theorem idempotent {q : Checked} (read : recordsFor p ts = .ok q.records) :
    recordsFor q ts = .ok q.records :=
  (projection read (fun _ m => .root m)).records.trans read

theorem recipe (h : Plans.Certificate p es trust opts obj pub mode sel out l ws hs) (row : r ∈ out.units)
    (covered : ∀ t ∈ ts, Required l.workers.graph.records (roots r) t) {g : Checked} (eq : g.records = r.records) :
    Projection l.workers.graph g ts := projection (eq ▸ inputs h row) covered

end ViveProofs.Packages.Records
