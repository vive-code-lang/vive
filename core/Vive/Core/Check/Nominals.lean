-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Names
import Vive.Core.Check.Declared

/-! Structural field typing and lookup after record layout ordering.
    Variant tag counts belong to the syntax producing a record; the
    declaration checker validates field types and unique names. -/
namespace Vive.Core

open Result

namespace Check

theorem params_distinct (hit : checkParams xs = .ok ()) : xs.Nodup := by
  obtain ⟨_,ok,_⟩ := bind_ok hit
  exact Identifier.distinct_iff.mp ok

theorem CheckedRecords.record (scope : CheckedRecords source rs) (member : r ∈ source) :
    checkRecord (findDecl? source Record.name) r = .ok () := forM_ok scope.fields member

private theorem layout (hit : checkRecord find r = .ok ()) :
    checkCases r = .ok () ∧ r.params.Nodup ∧ (r.fields.map Field.name).Nodup ∧ ∀ f ∈ r.fields, checkField find r f = .ok () := by
  unfold checkRecord at hit
  split at hit <;> try contradiction
  simp only [pure_bind] at hit
  obtain ⟨_,params,hit⟩ := bind_ok hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨_,fields,hit⟩ := bind_ok hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨_,counted,hit⟩ := bind_ok hit
  refine ⟨counted,params_distinct params,Identifier.distinct_iff.mp fields,?_⟩
  intro f h
  have ok := forM_ok hit h
  exact atSource_ok ok

theorem record_fields (hit : checkRecord find r = .ok ()) :
    r.params.Nodup ∧ (r.fields.map Field.name).Nodup ∧ ∀ f ∈ r.fields, checkField find r f = .ok () :=
  (layout hit).2

private theorem scoped_single (hit : Ty.scopedRoots? ty rs = some (.single root)) :
    ty.scopeRoot? rs = some root := by
  cases ty <;> try contradiction
  case destination t => cases Option.some.inj hit; rfl
  simp [Ty.scopedRoots?,ScopedRecords.roots?,Ty.scopeRoot?,ScopedRecords.root?,Option.bind_eq_some] at hit ⊢
  obtain ⟨r,h,ok⟩ := hit
  split at ok
  · cases Option.some.inj ok
  obtain ⟨v,found,eq⟩ := Option.bind_eq_some.mp ok
  cases ScopedRoots.single.inj (Option.some.inj eq)
  exact ⟨r,h,found⟩

private theorem anchor_eq (hit : checkCaseAnchor (findDecl? source Record.name) r t = .ok ()) (variant : !r.cases.isEmpty)
    (some_ : (t.scopedRoots? source).isSome) : t.scopeRoot? source = r.anchor := by
  unfold checkCaseAnchor at hit
  rw [if_pos variant] at hit
  unfold Ty.scopedRoots? at some_
  cases rs : ScopedRecords.roots? (findDecl? source Record.name) t with
  | none => simp [rs] at some_
  | some roots =>
    rw [rs] at hit
    cases roots with
    | pair => contradiction
    | single root =>
      simp only at hit
      split at hit <;> try contradiction
      exact (scoped_single rs).trans (eq_of_beq (by assumption))

theorem prefix_not_field (ok : checkField find r f = .ok ()) : f.ty ≠ .arrayPrefix n t := by
  obtain ⟨_,good,_⟩ := bind_ok ok
  intro eq; rw [eq] at good; contradiction

theorem field_type (hit : checkField (findDecl? source Record.name) r f = .ok ()) : Typing.FieldType source r f := by
  unfold checkField at hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  unfold Typing.FieldType
  simp only at hit ⊢
  generalize f.ty = t at hit ⊢
  by_cases host : r.isHostView
  · simp only [if_pos host] at hit ⊢
    split at hit <;> try contradiction
    all_goals first | exact ⟨rfl,host_type hit⟩ | exact ⟨rfl,Typing.Formed.word⟩ | exact ⟨rfl,Typing.Formed.boolean⟩
  simp only [if_neg host] at hit ⊢
  by_cases anchor : r.anchor.isSome
  · simp only [anchor,if_true,Bool.true_and] at hit ⊢
    split at hit
    · trivial
    · exact (validType_iff _ _ _ _).mp hit
    · rename_i elem
      cases elem <;> first | trivial | exact (validType_iff _ _ _ _).mp hit
    · rename_i _ noRef noSlice
      have simple : (t matches .bytes | .ref _ | .slice _) = false := by
        cases t <;> first | rfl | contradiction | exact (noRef _ rfl).elim | exact (noSlice _ rfl).elim
      simp only [simple,Bool.false_eq_true,if_false]
      obtain ⟨_,root,valid⟩ := bind_ok hit
      refine ⟨(validType_iff _ _ _ _).mp valid,?_⟩
      rintro ⟨_,variant,some_⟩
      exact anchor_eq root variant some_
  simp only [if_neg anchor] at hit
  simp [anchor]
  exact (validType_iff _ _ _ _).mp hit

def CaseShape (r : Record) :=
  r.cases.isEmpty ∨ ((r.cases.map Prod.fst).Nodup ∧ (r.cases.map Prod.snd).sum = r.fields.length)

theorem checkCases_iff (r : Record) : checkCases r = .ok () ↔ CaseShape r := by
  by_cases empty : r.cases.isEmpty
  · simp [checkCases,CaseShape,empty,pure,Except.pure]
  simp only [checkCases,CaseShape,empty,Bool.false_eq_true,if_false,false_or,pure_bind]
  constructor
  · intro ok
    obtain ⟨_,names,shape⟩ := bind_ok ok
    split at shape <;> try contradiction
    exact ⟨Identifier.distinct_iff.mp names,eq_of_beq (by assumption)⟩
  rintro ⟨names,shape⟩
  rw [(Identifier.distinct_iff (u := ())).mpr names,shape]
  simp [bind,Except.bind,pure,Except.pure]

theorem case_shape (ok : checkRecord find r = .ok ()) : CaseShape r :=
  (checkCases_iff r).mp (layout ok).1

theorem variant_shapes (done : checkDeclarations p locals concrete = .ok rs) :
    ∀ r ∈ p.records, CaseShape r := by
  exact fun _ h => case_shape ((records_checked done).record h)

theorem CheckedRecords.nominal (scope : CheckedRecords source rs) (h : r ∈ source) (shape : CaseShape r) :
    Typing.Nominal source r := by
  obtain ⟨params,names,fields⟩ := record_fields (scope.record h)
  exact ⟨params,names,shape,fun f hf => field_type (fields f hf)⟩

def SameLookup (rs ts : List Record) := findDecl? rs Record.name = findDecl? ts Record.name

theorem SameLookup.slot (same : SameLookup rs ts) : Typing.SlotType rs ps t = Typing.SlotType ts ps t := by
  unfold SameLookup at same
  unfold Typing.SlotType
  rw [same]

theorem SameLookup.root (same : SameLookup rs ts) (ty : Ty) : ty.scopeRoot? rs = ty.scopeRoot? ts := by
  unfold Ty.scopeRoot?
  rw [same]

theorem SameLookup.pair (same : SameLookup rs ts) (r : Record) :
    r.pairRoots? rs args = r.pairRoots? ts args := by
  unfold Record.pairRoots?
  rw [same]

theorem SameLookup.roots (same : SameLookup rs ts) (ty : Ty) : ty.scopedRoots? rs = ty.scopedRoots? ts := by
  unfold Ty.scopedRoots?
  rw [same]

theorem SameLookup.field (same : SameLookup rs ts) :
    Typing.FieldType rs r f = Typing.FieldType ts r f := by
  have eq : findDecl? rs Record.name = findDecl? ts Record.name := same
  simp only [Typing.FieldType,Record.sameRootField,same.slot,same.root,same.roots,eq]

theorem SameLookup.nominal (same : SameLookup rs ts) : Typing.Nominal rs r = Typing.Nominal ts r := by
  simp only [Typing.Nominal,same.field]

theorem declaration_lookup (done : checkDeclarations p locals concrete = .ok rs) : SameLookup p.records rs := by
  have scope := records_checked done
  exact findDecl?_perm scope.perm.symm scope.distinct

theorem declaration_nominal_iff (done : checkDeclarations p locals concrete = .ok rs) :
    (∀ r ∈ rs, Typing.Nominal rs r) ↔ ∀ r ∈ p.records, CaseShape r := by
  have member := declaration_records done
  constructor
  · exact fun all r h => (all r (member.mem_iff.mpr h)).2.2.1
  intro shape r h
  rw [← (declaration_lookup done).nominal]
  exact (records_checked done).nominal (member.mem_iff.mp h) (shape _ (member.mem_iff.mp h))

end Check
end Vive.Core
