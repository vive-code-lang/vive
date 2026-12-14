-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Signatures.Projection
import ViveProofs.Signatures.Modules
import ViveProofs.Signatures.Order

/-! S-TOOL-002, from the supplied module descriptors and checked
    declarations through the actual package signature request. -/
namespace ViveProofs.Signatures
open Lean Vive.Surface.Package Vive.Surface.Driver
open Vive.Compiler.Package (SignatureRequest)
open Vive.Core.Result (bind_ok)

structure Inventory (r : SignatureRequest) (ms : List Interface) (infos : List SignatureInfo)
    (forms : List TemplateInfo) : Prop where
  modules : Snapshot r.logical ms
  frames : r.frameInfos ms (r.displayTypes ms) = .ok infos
  templates : r.forms ms (r.displayTypes ms) = .ok forms

/-- A matching template permits an empty list of procedures. -/
def selection (r : SignatureRequest) (forms : List TemplateInfo) := if forms.isEmpty then r.entry else none

variable {r : SignatureRequest} {ms : List Interface} {infos : List SignatureInfo} {forms : List TemplateInfo}

private theorem reports (forms : List TemplateInfo) :
    (forms.mapM TemplateInfo.report).isOk ↔ ∀ f ∈ forms, f.report.isOk := by
  induction forms with
  | nil => simp [pure,Except.pure,Except.isOk,Except.toBool]
  | cons x xs ih =>
    simp only [List.mapM_cons,List.forall_mem_cons,←ih]
    cases x.report <;> cases xs.mapM TemplateInfo.report <;> simp [bind,Except.bind,pure,Except.pure,Except.isOk,Except.toBool]

theorem templates_iff (data : Json) (forms : List TemplateInfo) :
    (withTemplates data forms).isOk ↔ ∀ f ∈ forms, f.report.isOk := by
  unfold withTemplates
  split
  · rename_i empty
    cases forms <;> simp_all [pure,Except.pure,Except.isOk,Except.toBool]
  · let ordered := forms.mergeSort (·.name ≤ ·.name)
    have same : ordered.Perm forms := List.mergeSort_perm _ _
    simp only [←same.mem_iff,←reports]
    rw [List.mapM_toArray]
    unfold ordered
    cases (forms.mergeSort (·.name ≤ ·.name)).mapM TemplateInfo.report <;> rfl

private theorem Inventory.reply (h : Inventory r ms infos forms) :
    r.report = (signatureReport r.identity (selection r forms) infos.toArray >>= fun result =>
      withTemplates result forms) := by
  simp [SignatureRequest.report,selection,modules_iff.mpr h.modules,h.frames,h.templates,bind,Except.bind]

private theorem Inventory.all (h : Inventory r ms infos forms) : selected (selection r forms) infos = infos := by
  have mem := frame_rows h.frames
  apply List.filter_eq_self.mpr
  intro i hit
  cases no : forms.isEmpty <;> simp only [selection,no,Bool.false_eq_true,↓reduceIte]
  · rfl
  · exact ((mem i).mp hit).matches

private theorem exists_name (done : signatureReport path only rows = .ok j) : requested only rows.toList := by
  cases only with
  | none => simp [requested]
  | some name =>
    by_cases h : requested (some name) rows.toList
    · exact h
    obtain ⟨_,bad⟩ := missing (path := path) h
    rw [bad] at done
    contradiction

private theorem accepted (ok : r.report = .ok result) :
    ∃ ms infos forms, Inventory r ms infos forms ∧ requested (selection r forms) infos ∧
      ∀ f ∈ forms, f.report.isOk := by
  obtain ⟨ms,read,more⟩ := bind_ok ok
  obtain ⟨rows,frames,more⟩ := bind_ok more
  obtain ⟨forms,templates,more⟩ := bind_ok more
  obtain ⟨data,reply,projection⟩ := bind_ok more
  exact ⟨ms,rows,forms,⟨modules_iff.mp read,frames,templates⟩,by simpa [selection] using exists_name reply,
    (templates_iff data forms).mp (by rw [projection]; rfl)⟩

/-- A matching request also needs a report for every selected template. -/
theorem query_iff : r.report.isOk ↔
    ∃ ms infos forms, Inventory r ms infos forms ∧ requested (selection r forms) infos ∧
      ∀ f ∈ forms, f.report.isOk := by
  constructor
  · intro pass
    cases h : r.report with
    | error => rw [h] at pass; contradiction
    | ok result => exact accepted h
  · rintro ⟨ms,infos,forms,h,matched,display⟩
    obtain ⟨_,_,_,reply⟩ := (report_iff r.identity (selection r forms) infos.toArray).mpr (by simpa using matched)
    rw [h.reply,reply]
    exact (templates_iff _ forms).mpr display

/-- Each row is the display of exactly a selected public alias and its
    defining header. Sorting retains the inventory's multiplicities. -/
theorem checked_report (ok : r.report = .ok result) :
    ∃ ms infos forms rows, Inventory r ms infos forms ∧ Sorted rows ∧ rows.Perm infos ∧
      withTemplates (encode rows) forms = .ok result ∧
      ∀ i, i ∈ rows ↔ Produced r ms i := by
  obtain ⟨ms,infos,forms,h,matched,_⟩ := accepted ok
  obtain ⟨rows,ordered,perm,reply⟩ := (report_iff r.identity (selection r forms) infos.toArray).mpr (by simpa using matched)
  have same : rows.Perm infos := by simpa [h.all] using perm
  have mem := frame_rows h.frames
  rw [h.reply,reply] at ok
  exact ⟨ms,infos,forms,rows,h,ordered,same,ok,fun i => same.mem_iff.trans (mem i)⟩

/-- Changing enumeration order leaves a successful query unchanged if
    the selected names are unique and their displayed metadata agrees. -/
theorem visible_agreement (left : Inventory r ms infos forms) (right : Inventory s ns others forms)
    (entry : r.entry = s.entry) (perm : infos.Perm others)
    (unique : ∀ x ∈ infos, ∀ y ∈ others, x.name = y.name → x = y)
    (ok : r.report = .ok result) : s.report = .ok result := by
  rw [left.reply] at ok
  have same : selection r forms = selection s forms := by simp [selection,entry]
  obtain ⟨_,reply,_⟩ := bind_ok ok
  have hit := exists_name reply
  have also : requested (selection r forms) others.toArray.toList := by
    simpa [requested,perm.mem_iff] using hit
  have paired : signatureReport r.identity (selection r forms) infos.toArray =
      signatureReport s.identity (selection r forms) others.toArray := by
    apply report_congr hit also
    · simpa only [List.toList_toArray,left.all,show selected (selection r forms) others = others by rw [same,right.all]] using perm
    · intro x y a b equal
      apply unique x _ y _ equal
      · simpa using (mem_selected.mp a).1
      · simpa using (mem_selected.mp b).1
  rw [right.reply,←same,←paired]
  exact ok

theorem malformed (pairs : jsonPairs r.logical = .ok entries) (row : (key,api) ∈ entries)
    (bad : ¬ ∃ m, Interface.fromApi api = .ok m ∧ m.origin = key) :
    ∃ e, r.report = .error e := by
  cases h : r.report with
  | error e => exact ⟨e,rfl⟩
  | ok j =>
    obtain ⟨_,_,_,seen,_⟩ := accepted h
    obtain ⟨m,_,read⟩ := seen.modules.read pairs row
    exact (bad ⟨m,read⟩).elim

end ViveProofs.Signatures
