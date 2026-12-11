-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Roles
import Vive.Core.Check.Nominals
import Vive.Core.Check.Provenance

/-! A projected position has one declared anchor. A paired product
    instead obtains its two anchors from the named field roles. -/
namespace Vive.Core.Check
open Result

private theorem projections_checked (done : checkRecord find r = .ok ()) : checkProjections find r = .ok () := by
  unfold checkRecord at done
  split at done <;> try contradiction
  simp only [pure_bind] at done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,ok,_⟩ := bind_ok done
  exact atSource_ok ok

theorem projection_anchors (checked : checkProjections find r = .ok ()) : Typing.Anchors r := by
  unfold checkProjections at checked
  constructor
  · intro field
    obtain ⟨_,via⟩ := Option.isSome_iff_exists.mp field
    cases eq : r.anchor <;> try rfl
    have no : ScopedRecords.projection? find r = none := by
      unfold ScopedRecords.projection?
      cases r.anchorField <;> simp [eq,Option.bind]
    simp only [via,no] at checked
    repeat' first | contradiction | split at checked
  · intro pair
    obtain ⟨⟨_,_⟩,roles⟩ := Option.isSome_iff_exists.mp pair
    cases eq : r.anchor <;> try rfl
    simp only [roles,eq,Option.isNone_some,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte] at checked
    repeat' first | contradiction | split at checked
  · intro pair
    obtain ⟨⟨_,_⟩,roles⟩ := Option.isSome_iff_exists.mp pair
    cases flag : r.cases.isEmpty <;> try rfl
    simp only [roles,flag,Bool.false_eq_true,↓reduceIte] at checked
    repeat' first | contradiction | split at checked

private theorem projection_roles (checked : checkProjections find r = .ok ()) (pair : r.pairedFields.isSome) :
    (ScopedRecords.pair? find r (r.params.map Ty.var)).isSome := by
  unfold checkProjections at checked
  obtain ⟨⟨_,_⟩,roles⟩ := Option.isSome_iff_exists.mp pair
  cases flag : (ScopedRecords.pair? find r (r.params.map Ty.var)).isSome <;> try rfl
  simp only [roles,flag,Bool.false_eq_true,↓reduceIte] at checked
  repeat' first | contradiction | split at checked

theorem declaration_roles (done : checkDeclarations p locals concrete = .ok rs) : Typing.PairRoles rs := by
  have scope := records_checked done
  intro r mem pair
  have origin := scope.perm.mem_iff.mp mem
  rw [←(declaration_lookup done).pair]
  exact projection_roles (projections_checked (scope.record origin)) pair

theorem declaration_anchors (done : checkDeclarations p locals concrete = .ok rs) (member : r ∈ rs) : Typing.Anchors r := by
  have scope := records_checked done
  exact projection_anchors (projections_checked (scope.record (scope.perm.mem_iff.mp member)))

private theorem exclusive_claim (anchors : ∀ r ∈ rs, Typing.Anchors r)
    (ok : checkPosition (findDecl? rs Record.name) (.direct d) s = .ok name)
    (arg : s ∈ d.args) (mutable_ : s.ty.mutablePosition rs) :
    ∃ src, s.exactRoot? = some src ∧ name = some src := by
  cases found : s.ty.scopeRoot? rs
  · simp [Ty.mutablePosition,found] at mutable_
  rename_i root
  have bytes : (root.byteCarrier == .mutbytes) = true := by simpa [Ty.mutablePosition,found] using mutable_
  have single := Typing.Anchors.single anchors found
  change ScopedRecords.roots? (findDecl? rs Record.name) s.ty = some (.single root) at single
  have formal : (PositionViews.direct d).formal s.name := List.any_eq_true.mpr ⟨s,arg,by simp⟩
  unfold checkPosition at ok
  rw [single] at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i src eq
  obtain ⟨_,_,arrived⟩ := Result.bind_ok ok
  simp only [bytes,formal,Bool.and_self,↓reduceIte] at arrived
  exact ⟨src,eq, (Except.ok.inj arrived).symm⟩

/-- Distinct formal positions attached to one mutable byte descriptor
    cannot both be live at entry or on either exit. -/
theorem mutable_positions_exclusive (checked : checkDeclarations p locals mode = .ok rs)
    (here : d ∈ locals.getD p.procs) (ha : a ∈ d.args) (hb : b ∈ d.args) (different : a ≠ b)
    (ma : a.ty.mutablePosition rs) (mb : b.ty.mutablePosition rs) (same : a.exactRoot? = b.exactRoot?) :
    ((a.live && b.live) || (d.liveOnExit true a && d.liveOnExit true b) ||
      (d.liveOnExit false a && d.liveOnExit false b)) = false := by
  have ok := (declared_checks (decl_slots (local_decl (declaration_local checked here)).1)).1
  rw [declaration_lookup checked] at ok
  obtain ⟨table,all⟩ := registered_positions ok
  have owner (s : Slot) (arg : s ∈ d.args) (mutable_ : s.ty.mutablePosition rs) :
      ∃ src, s.exactRoot? = some src ∧ table.Registered (.direct d) src s := by
    obtain ⟨_,accepted,held⟩ := all s (by simp [Proc.slots,arg])
    obtain ⟨src,eq,named⟩ := exclusive_claim (fun _ m => declaration_anchors checked m) accepted arg mutable_
    exact ⟨src,eq,held _ named⟩
  obtain ⟨_,ax,x⟩ := owner a ha ma
  obtain ⟨_,by_,y⟩ := owner b hb mb
  cases Option.some.inj (ax.symm.trans (same.trans by_))
  exact x.exclusive y different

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
