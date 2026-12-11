-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Records
import Vive.Frontend.RecordForms

/-! Each source variant arm contributes a fresh tag and exactly the
    number of fields recorded under that tag. The declaration checker
    can then recover the nominal typing rules after layout ordering. -/

namespace Vive.Frontend

open Core Result

open RecordSource (Arm)

private theorem fresh (h : RecordSource.readArm resolve raw tags words = .ok arm) : arm.1 ∉ tags := by
  unfold RecordSource.readArm at h
  split at h <;> try contradiction
  obtain ⟨name,_,h⟩ := bind_ok h
  by_cases seen : tags.contains name
  · simp [seen,throw,bind,Except.bind] at h
  simp only [seen,Bool.false_eq_true,if_false,pure_bind] at h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  split at h <;> cases h
  exact seen

private theorem gather (h : RecordSource.readArms.gather resolve raw groups tags rev = .ok rs) :
    ∃ arms : List Arm, rs = rev.reverse ++ arms ∧ (arms.map Prod.fst).Nodup ∧ ∀ a ∈ arms, a.1 ∉ tags := by
  induction groups generalizing tags rev with
  | nil => cases h; exact ⟨[],by simp⟩
  | cons words groups ih =>
    obtain ⟨a,one,more⟩ := bind_ok h
    obtain ⟨as,eq,distinct_,free⟩ := ih more
    have sep : ∀ x ∈ as, a.1 ≠ x.1 ∧ x.1 ∉ tags := by
      intro x mem
      simpa only [Std.HashSet.mem_insert, beq_iff_eq, not_or] using free x mem
    refine ⟨a :: as,by simpa using eq, List.nodup_cons.mpr ⟨?_,distinct_⟩,?_⟩
    · rintro mem
      obtain ⟨x,member,same⟩ := List.mem_map.mp mem
      exact (sep x member).1 same.symm
    · exact List.forall_mem_cons.mpr ⟨fresh one,fun x m => (sep x m).2⟩

theorem RecordSource.readArms_distinct (h : RecordSource.readArms resolve raw tokens = .ok arms) :
    (arms.map Prod.fst).Nodup := by
  obtain ⟨_,rfl,ok,_⟩ := gather h
  exact ok

theorem RecordSource.case_shape (ok : RecordSource.declaration resolve raw = .ok r) : Typing.CaseShape r := by
  unfold RecordSource.declaration at ok
  split at ok
  · unfold RecordSource.vtable at ok
    simp only [pure_bind] at ok
    split at ok
    · obtain ⟨_,_,ok⟩ := bind_ok ok
      cases ok
      exact .inl rfl
    · cases ok
  · obtain ⟨a,_,ok⟩ := bind_ok ok
    split at ok
    · obtain ⟨arms,scan,ok⟩ := bind_ok ok
      cases ok
      apply Or.inr
      constructor
      · simpa [RecordSource.variant,Function.comp_def] using RecordSource.readArms_distinct scan
      · simp [RecordSource.variant,RecordSource.common,Arm.fields,List.length_flatMap,Function.comp_def]
    · simp only [pure_bind] at ok
      obtain ⟨⟨_,_⟩,_,ok⟩ := bind_ok ok
      cases ok
      exact .inl rfl

theorem RecordSource.Issued.shape (hit : RecordSource.Issued r) : Typing.CaseShape r := by
  obtain ⟨_,_,_,_,_,built⟩ := hit
  exact RecordSource.case_shape built

theorem declarations_shape (hit : declarations modules = .ok decls) :
    ∀ r ∈ decls.program.records, Typing.CaseShape r :=
  fun r h => (declarations_issued hit r h).shape

theorem package_shape (hit : packageDeclarations modules imports = .ok (decls,headers)) :
    ∀ r ∈ decls.program.records, Typing.CaseShape r :=
  fun r h => (package_issued hit r h).shape

end Vive.Frontend
