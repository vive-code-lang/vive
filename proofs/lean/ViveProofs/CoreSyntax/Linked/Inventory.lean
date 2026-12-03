-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Inputs
import ViveProofs.CoreSyntax.Header.Clauses

/-! Classification of source declarations precedes typing. The
    procedure inventory contains exactly the selected raw inputs
    in the source module's declaration order. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Core.Syntax (RawProc)
open Vive.Frontend (Inputs parseModule locatedLine)
open Vive.Frontend.Inputs (Item classify)
open Vive.Source (Declaration Module)
open Header (bind_iff)

def raw? : Item → Option RawProc
  | .proc r => some r
  | _ => none

def select (path : String) (d : Declaration) := (classify path d).toOption.bind raw?

theorem selected_iff (path : String) (d : Declaration) :
    select path d = some r ↔ classify path d = .ok (.proc r) := by
  unfold select
  cases classify path d with
  | error e => simp [Except.toOption]
  | ok item => cases item <;> simp [Except.toOption,raw?]

private theorem appended (doc : Inputs) (item : Item) :
    (doc.append item).path = doc.path ∧
      (doc.append item).procs.toList = doc.procs.toList ++ (raw? item).toList := by
  cases item <;> simp [Inputs.append,raw?]

private theorem added (h : Inputs.add doc d = .ok out) :
    out.path = doc.path ∧ out.procs.toList = doc.procs.toList ++ (select doc.path d).toList := by
  unfold Inputs.add at h
  obtain ⟨item,kind,step⟩ := (bind_iff ..).mp h
  simp only [select,kind,Except.toOption,Option.bind_some]
  let before := {doc with started := doc.started || d.header.words.head? != some "import"}
  have eq : out = before.append item := by
    dsimp only at step
    split at step
    · split at step
      · cases step
      · exact (Except.ok.inj step).symm
    · exact (Except.ok.inj step).symm
  rw [eq]
  exact appended before item

private theorem ordered (ds : List Declaration) (h : ds.foldlM Inputs.add doc = .ok out) :
    out.path = doc.path ∧ out.procs.toList = doc.procs.toList ++ ds.filterMap (select doc.path) := by
  induction ds generalizing doc with
  | nil => cases h; simp
  | cons d ds ih =>
    rw [List.foldlM_cons,bind_iff] at h
    obtain ⟨mid,first,rest⟩ := h
    obtain ⟨loc,procs⟩ := added first
    obtain ⟨file,rows⟩ := ih rest
    rw [rows,procs,loc,List.append_assoc]
    refine ⟨file.trans loc,?_⟩
    cases eq : select doc.path d <;> simp [eq]

private theorem all_items (ds : List Declaration) (h : ds.foldlM Inputs.add doc = .ok out) (mem : d ∈ ds) :
    ∃ item, classify out.path d = .ok item := by
  induction ds generalizing doc with
  | nil => cases mem
  | cons a ds ih =>
    rw [List.foldlM_cons,bind_iff] at h
    obtain ⟨mid,first,rest⟩ := h
    rcases List.mem_cons.mp mem with rfl | member
    · rw [(ordered _ rest).1,(added first).1]
      unfold Inputs.add at first
      obtain ⟨item,hit,_⟩ := (bind_iff ..).mp first
      exact ⟨item,hit⟩
    · exact ih rest member

theorem classified (h : parseModule m = .ok f) (mem : d ∈ m.declarations.toList) :
    ∃ item, classify f.path d = .ok item := by
  rw [parseModule,←Array.foldlM_toList] at h
  exact all_items _ h mem

theorem inventory (h : parseModule m = .ok f) :
    f.path = m.file.getD "" ∧ f.procs.toList = m.declarations.toList.filterMap (select f.path) := by
  rw [parseModule,←Array.foldlM_toList] at h
  obtain ⟨loc,rows⟩ := ordered _ h
  rw [loc]
  exact ⟨rfl,rows⟩

theorem raw_member (h : parseModule m = .ok f) :
    r ∈ f.procs.toList ↔ ∃ d ∈ m.declarations.toList, classify f.path d = .ok (.proc r) := by
  simp only [(inventory h).2,List.mem_filterMap,selected_iff]

end ViveProofs.CoreSyntax.Linked
