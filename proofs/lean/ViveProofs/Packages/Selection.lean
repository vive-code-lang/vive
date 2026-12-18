-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Provenance
import Vive.Core.Check.Requirements
import Vive.Compiler.Package.Admission

namespace Vive.Core.AdmissionInstances

private theorem find_decls {qs : List CheckedProc} {ds : List Proc}
    (hit : (qs.zip ds).find? (fun x => x.1.decl.name == name) = some (q,d)) :
    (qs.zip (qs.map (·.decl))).find? (fun x => x.1.decl.name == name) = some (q,q.decl) := by
  induction qs generalizing ds with
  | nil => simp at hit
  | cons p ps ih =>
    cases ds <;> by_cases yes : p.decl.name = name <;> simp_all
    exact ih hit

private theorem views_decls {p : Checked} {ds : List Proc} {xs : List (ProcInstance × String)}
    (ok : xs.mapM (view dispatch (bodyIndex p ds)) = .ok rows) :
    ∃ ys, xs.mapM (view dispatch (bodyIndex p (p.procs.map (·.decl)))) = .ok ys ∧ ys.unzip.1 = rows.unzip.1 := by
  induction xs generalizing rows with
  | nil => cases ok; exact ⟨[], rfl, rfl⟩
  | cons row xs ih =>
    rw [List.mapM_cons] at ok ⊢
    obtain ⟨a,found,ok⟩ := Result.bind_ok ok
    obtain ⟨rest,done,eq⟩ := Result.bind_ok ok
    cases Except.ok.inj eq
    obtain ⟨ys,ran,same⟩ := ih done
    rcases row with ⟨inst,sym⟩
    unfold view at found
    dsimp only at found
    split at found
    next q d hit =>
      cases Except.ok.inj found
      refine ⟨(instantiate dispatch q inst sym,q.decl) :: ys, ?_, by simpa using same⟩
      simp [view, bodyIndex, Analysis.NameIndex.first, find_decls hit, ran, bind, Except.bind, pure, Except.pure]
    next => contradiction

/-- Replacing source annotations with checked declarations preserves successful instance selection. -/
private theorem prepare_decls (run : prepare p inst src = .ok (graph,visits,origins)) :
    ∃ ds, prepare p inst (p.procs.map (·.decl)) = .ok (graph,visits,ds) := by
  unfold prepare at run ⊢
  dsimp only at run ⊢
  split at run <;> rename_i reuse
  · rw [if_pos reuse]
    cases Except.ok.inj run
    exact ⟨_,rfl⟩
  simp only [if_neg reuse,pure_bind] at run ⊢
  obtain ⟨xs,got,done⟩ := Result.bind_ok run
  obtain ⟨ys,made,same⟩ := views_decls got
  simp only [made,bind,Except.bind] at done ⊢
  cases Except.ok.inj done
  rw [same]
  exact ⟨_,rfl⟩

end Vive.Core.AdmissionInstances

namespace Vive.Compiler.Package
open Core

/-- A saved declaration query starts with exactly the instances visited
    during the same successful package admission. -/
theorem initial_instances (ran : Core.checkPackage p env memo = .ok s) :
    s.checked.methodInstances = .ok s.initial := by
  unfold checkPackage at ran
  obtain ⟨unit,_,_,ready,_⟩ := Admission.prepared_output ran
  obtain ⟨g,_,_,_,_,rfl⟩ := Admission.checked_graph ran ready
  exact g.methods

/-- Reusing the graph selected during admission gives the same publication
    result as selecting instances again from the checked declarations. -/
theorem selected_graph (ran : Core.checkPackage p env memo = .ok s) :
    publicationGraph s.checked s.selected = publicationGraph s.checked := by
  unfold checkPackage at ran
  obtain ⟨unit,_,_,ready,_⟩ := Admission.prepared_output ran
  obtain ⟨safe,visits,_,_,h,_,rfl⟩ := Admission.checked_inference ran ready
  change publicationGraph unit.checked (if Admission.specializes unit.checked then some safe else none) =
    publicationGraph unit.checked
  cases extra : optionalReads? unit.checked
  case some chosen => simp [publicationGraph,extra]
  by_cases special : Admission.specializes unit.checked
  · rw [if_pos special]
    unfold publicationGraph
    simp only [extra]
    obtain ⟨_,got,run⟩ := h
    rw [if_pos special] at run
    obtain ⟨_,run⟩ := run
    obtain ⟨_,made⟩ := AdmissionInstances.prepare_decls run
    have visit : (unit.checked.methods.isEmpty && !unit.checked.needsLogicalInstances) = false := by
      cases m : unit.checked.methods with
      | nil => simpa [Admission.specializes,m,MethodTable.preparesInstances] using special
      | cons => simp
    have plain : (unit.checked.methods.isEmpty && !(unit.checked.records.any StorageProvider.has ||
        unit.checked.maySpecializeReads || unit.checked.needsLogicalInstances)) = false := by
      cases (unit.checked.records.any StorageProvider.has || unit.checked.maySpecializeReads) <;> simp [visit]
    simp only [Checked.methodInstances,plain,visit,Bool.false_eq_true,↓reduceIte] at got ⊢
    rw [got]
    simp [bind,Except.bind,made,pure,Except.pure]
  · rw [if_neg special]

/-- Both publication paths retain the source procedures. The selection
    pass can also issue concrete instances for generic calls. -/
theorem publication_cases (ran : publicationGraph p = .ok s) :
    s = p ∨ ∃ inst visits origins,
      AdmissionInstances.prepare p inst (p.procs.map (·.decl)) = .ok (s,visits,origins) := by
  cases extra : optionalReads? p
  case some chosen =>
    simp [publicationGraph,extra] at ran
    cases Except.ok.inj ran
    exact Or.inr ⟨chosen.instances,chosen.prepared⟩
  by_cases plain : p.methods.isEmpty && !(p.records.any StorageProvider.has || p.maySpecializeReads || p.needsLogicalInstances)
  · simp only [publicationGraph,extra,if_pos plain] at ran
    exact Or.inl (Except.ok.inj ran).symm
  simp only [publicationGraph,extra,if_neg plain,pure_bind] at ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  obtain ⟨⟨_,_,_⟩,prepared,done⟩ := Result.bind_ok ran
  cases done
  exact Or.inr ⟨_,_,_,prepared⟩

end Vive.Compiler.Package
