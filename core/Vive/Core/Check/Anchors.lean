-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Roles
import Vive.Core.Check.Nominals
import Vive.Core.Check.Provenance

/-! A projected position has one declared anchor. A paired product
    instead obtains its two anchors from the named field roles. -/
namespace Vive.Core.Check
open Result

private theorem projections_checked (done : checkRecord p find r = .ok ()) : checkProjections p r = .ok () := by
  unfold checkRecord at done
  split at done <;> try contradiction
  simp only [pure_bind] at done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,ok,_⟩ := bind_ok done
  exact ok

theorem projection_anchors (checked : checkProjections p r = .ok ()) : Typing.Anchors r := by
  unfold checkProjections at checked
  constructor
  · intro field
    cases eq : r.anchor <;> try rfl
    have no : r.rootProjection? p.records = none := by
      unfold Record.rootProjection?
      cases r.anchorField <;> simp [eq,Option.bind]
    simp only [field,↓reduceIte,no] at checked
    repeat' first | contradiction | split at checked
  · intro pair
    cases eq : r.anchor <;> try rfl
    simp only [pair,eq,Option.isNone_some,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte] at checked
    repeat' first | contradiction | split at checked
  · intro pair
    cases flag : r.cases.isEmpty <;> try rfl
    simp only [pair,flag,Bool.false_eq_true,↓reduceIte] at checked
    repeat' first | contradiction | split at checked

private theorem projection_roles (checked : checkProjections p r = .ok ()) (pair : r.pairedFields.isSome) :
    (r.pairRoots? p.records (r.params.map Ty.var)).isSome := by
  unfold checkProjections at checked
  cases flag : (r.pairRoots? p.records (r.params.map Ty.var)).isSome <;> try rfl
  simp only [pair,flag,Bool.false_eq_true,↓reduceIte] at checked
  repeat' first | contradiction | split at checked

theorem declaration_roles (done : checkDeclarations p locals concrete = .ok rs) : Typing.PairRoles rs := by
  obtain ⟨_,checked⟩ := records_checked done
  intro r mem pair
  have origin := (declaration_records done).mem_iff.mp mem
  rw [←(declaration_lookup done).pair]
  exact projection_roles (projections_checked (record_checked checked origin)) pair

theorem declaration_anchors (done : checkDeclarations p locals concrete = .ok rs) (member : r ∈ rs) : Typing.Anchors r := by
  obtain ⟨_,checked⟩ := records_checked done
  exact projection_anchors (projections_checked (record_checked checked ((declaration_records done).mem_iff.mp member)))

end Vive.Core.Check

namespace Vive.Core

theorem Admission.anchors (h : Admission.prepareBindings p recheck imports memo excluded = .ok unit)
    (member : r ∈ unit.checked.records) : Typing.Anchors r := by
  obtain ⟨_,_,_,_,checks⟩ := Admission.prepared_records h
  exact Check.declaration_anchors checks member

theorem check_anchors (done : check p = .ok checked) (member : r ∈ checked.records) : Typing.Anchors r := by
  obtain ⟨_,read,rfl⟩ := check_prepared done
  exact Admission.anchors read member

theorem KeyLower.ConcreteImage.recheck_anchors {image : KeyLower.ConcreteImage}
    (done : image.recheck = .ok checked) (member : r ∈ checked.records) : Typing.Anchors r := by
  obtain ⟨_,read,rfl⟩ := image.recheck_prepared done
  exact Admission.anchors read member

end Vive.Core
