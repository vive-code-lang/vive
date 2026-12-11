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

theorem records_checked (hit : checkDeclarations p locals concrete = .ok rs) :
    ∃ ordered, checkRecords p = .ok ordered := by
  obtain ⟨_,h,_⟩ := bind_ok hit
  exact ⟨_,h⟩

theorem records_distinct (hit : checkRecords p = .ok rs) : (p.records.map Record.name).Nodup := by
  obtain ⟨_,h,_⟩ := bind_ok hit
  exact Identifier.distinct_iff.mp h

theorem record_checked (hit : checkRecords p = .ok rs) (member : r ∈ p.records) :
    checkRecord p (findRecord p) r = .ok () := by
  obtain ⟨_,_,next⟩ := bind_ok hit
  obtain ⟨_,each,_⟩ := bind_ok next
  let index := Std.HashMap.ofList (p.records.map fun r => (r.name,r))
  have names : indexedRecord index = findRecord p := by
    funext n
    unfold indexedRecord findRecord index
    rw [indexed_findDecl? (records_distinct hit)]
  have out := forM_ok each member
  change checkRecord p (indexedRecord index) r = _ at out
  rw [names] at out
  exact out

private theorem layout (hit : checkRecord p find r = .ok ()) :
    checkCases r = .ok () ∧ r.params.Nodup ∧ (r.fields.map Field.name).Nodup ∧ ∀ f ∈ r.fields, checkField p find r f = .ok () := by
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

theorem record_fields (hit : checkRecord p find r = .ok ()) :
    r.params.Nodup ∧ (r.fields.map Field.name).Nodup ∧ ∀ f ∈ r.fields, checkField p find r f = .ok () :=
  (layout hit).2

private theorem scoped_single (hit : Ty.scopedRoots? ty rs = some (.single root)) :
    ty.scopeRoot? rs = some root := by
  cases ty <;> try contradiction
  case destination t => cases Option.some.inj hit; rfl
  simp [Ty.scopedRoots?,Ty.scopeRoot?,Option.bind_eq_some] at hit ⊢
  obtain ⟨r,h,ok⟩ := hit
  split at ok
  · cases Option.some.inj ok
  obtain ⟨v,found,eq⟩ := Option.bind_eq_some.mp ok
  cases ScopedRoots.single.inj (Option.some.inj eq)
  exact ⟨r,h,found⟩

private theorem anchor_eq (hit : checkCaseAnchor p r t = .ok ()) (variant : !r.cases.isEmpty)
    (some_ : (t.scopedRoots? p.records).isSome) : t.scopeRoot? p.records = r.anchor := by
  unfold checkCaseAnchor at hit
  rw [if_pos variant] at hit
  cases rs : t.scopedRoots? p.records with
  | none => simp [rs] at some_
  | some roots =>
    rw [rs] at hit
    cases roots with
    | pair => contradiction
    | single root =>
      simp only at hit
      split at hit <;> try contradiction
      exact (scoped_single rs).trans (eq_of_beq (by assumption))

theorem prefix_not_field (ok : checkField p find r f = .ok ()) : f.ty ≠ .arrayPrefix n t := by
  obtain ⟨_,good,_⟩ := bind_ok ok
  intro eq; rw [eq] at good; contradiction

theorem field_type (hit : checkField p (findRecord p) r f = .ok ()) : Typing.FieldType p.records r f := by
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
    · exact (validTy_iff p).mp hit
    · rename_i elem
      cases elem <;> first | trivial | exact (validTy_iff p).mp hit
    · rename_i _ noRef noSlice
      have simple : (t matches .bytes | .ref _ | .slice _) = false := by
        cases t <;> first | rfl | contradiction | exact (noRef _ rfl).elim | exact (noSlice _ rfl).elim
      simp only [simple,Bool.false_eq_true,if_false]
      obtain ⟨_,root,valid⟩ := bind_ok hit
      refine ⟨(validTy_iff p).mp valid,?_⟩
      rintro ⟨_,variant,some_⟩
      exact anchor_eq root variant some_
  simp only [if_neg anchor] at hit
  simp [anchor]
  exact (validTy_iff p).mp hit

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

theorem case_shape (ok : checkRecord p find r = .ok ()) : CaseShape r :=
  (checkCases_iff r).mp (layout ok).1

theorem variant_shapes (done : checkDeclarations p locals concrete = .ok rs) :
    ∀ r ∈ p.records, CaseShape r := by
  obtain ⟨_,checked⟩ := records_checked done
  exact fun _ h => case_shape (record_checked checked h)

theorem record_nominal (hit : checkRecords p = .ok rs) (h : r ∈ p.records) (shape : CaseShape r) :
    Typing.Nominal p.records r := by
  obtain ⟨params,names,fields⟩ := record_fields (record_checked hit h)
  exact ⟨params,names,shape,fun f hf => field_type (fields f hf)⟩

def SameLookup (rs ts : List Record) := findDecl? rs Record.name = findDecl? ts Record.name

theorem SameLookup.windowOwner (same : SameLookup rs ts) (ty : Ty) : ty.isWindowOwner rs = ty.isWindowOwner ts := by
  unfold SameLookup at same
  cases ty <;> simp only [Ty.isWindowOwner, same]

theorem SameLookup.slot (same : SameLookup rs ts) : Typing.SlotType rs ps t = Typing.SlotType ts ps t := by
  unfold SameLookup at same
  unfold Typing.SlotType
  rw [same]

theorem SameLookup.root (same : SameLookup rs ts) (ty : Ty) : ty.scopeRoot? rs = ty.scopeRoot? ts := by
  cases ty <;> try rfl
  rename_i n args
  change (findDecl? rs Record.name n).bind _ = (findDecl? ts Record.name n).bind _
  rw [same]

theorem SameLookup.pair (same : SameLookup rs ts) (r : Record) :
    r.pairRoots? rs args = r.pairRoots? ts args := by
  simp only [Record.pairRoots?,same.root]

theorem SameLookup.roots (same : SameLookup rs ts) (ty : Ty) : ty.scopedRoots? rs = ty.scopedRoots? ts := by
  cases ty <;> try rfl
  rename_i n args
  simp only [Ty.scopedRoots?,same.pair]
  change (findDecl? rs Record.name n).bind _ = (findDecl? ts Record.name n).bind _
  rw [same]

theorem SameLookup.field (same : SameLookup rs ts) :
    Typing.FieldType rs r f = Typing.FieldType ts r f := by
  have eq : findDecl? rs Record.name = findDecl? ts Record.name := same
  simp only [Typing.FieldType,Record.sameRootField,same.slot,same.root,same.roots,eq]

theorem SameLookup.nominal (same : SameLookup rs ts) : Typing.Nominal rs r = Typing.Nominal ts r := by
  simp only [Typing.Nominal,same.field]

theorem declaration_lookup (done : checkDeclarations p locals concrete = .ok rs) : SameLookup p.records rs := by
  obtain ⟨_,checked⟩ := records_checked done
  exact findDecl?_perm (declaration_records done).symm (records_distinct checked)

theorem declaration_nominal_iff (done : checkDeclarations p locals concrete = .ok rs) :
    (∀ r ∈ rs, Typing.Nominal rs r) ↔ ∀ r ∈ p.records, CaseShape r := by
  have member := declaration_records done
  constructor
  · exact fun all r h => (all r (member.mem_iff.mpr h)).2.2.1
  intro shape r h
  obtain ⟨_,checked⟩ := records_checked done
  rw [← (declaration_lookup done).nominal]
  exact record_nominal checked (member.mem_iff.mp h) (shape _ (member.mem_iff.mp h))

end Check
end Vive.Core
