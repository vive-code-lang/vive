-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Plain
import ViveProofs.CoreSyntax.Headers.Frame

/-! Preparing a physical Core provider populates its symbol scope
    while retaining the original text and its row boundaries. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source

theorem expand_original (raw : needsFrameImports text = false) :
    expandFrame file text families codes = .ok none := by
  obtain ⟨rows,stop,doc⟩ := Document.exists text
  unfold expandFrame
  split
  · rename_i h
    obtain ⟨r,m,head⟩ := doc.any_iff.mp h
    have bad : needsFrameImports text := by
      unfold needsFrameImports
      exact doc.any_iff.mpr ⟨r,m,by simp [head]⟩
    rw [raw] at bad
    contradiction
  · rfl

theorem localNames_original (raw : needsFrameImports text = false) :
    LocalNames.read file text hidden types = .ok {} := by
  obtain ⟨rows,_,doc⟩ := Document.exists text
  let pick := fun (r : Rows.Row) => if LocalNames.starts r.slice && !hidden.contains r.number then some r else none
  have none : rows.filterMap pick = [] := by
    refine List.filterMap_eq_nil_iff.mpr ?_
    intro r mem
    cases h : LocalNames.starts r.slice
    · simp [pick,h]
    · have bad : needsFrameImports text := by
        unfold needsFrameImports
        exact doc.any_iff.mpr ⟨r,mem,by simp [Bodies.isHeaderDirective,h]⟩
      rw [raw] at bad
      contradiction
  have empty : Rows.collectWith text pick {} #[] = #[] := by
    have collected := doc.trace.collectWith pick #[]
    simpa [none] using collected
  unfold pick at empty
  unfold LocalNames.read
  rw [empty]
  rfl

theorem Original.ofHeaders (raw : needsFrameImports text = false)
    (bound : ViveProofs.CoreSyntax.Headers.Bound text file exports types locate p codes) : Original (some p) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨_,_,_,_,rfl⟩ := bound
    rfl
  · obtain ⟨names,read,_,_,rfl⟩ := bound
    rw [localNames_original raw] at read
    cases read
    rfl
  intro n
  change p.interfaces[n]? = Option.none
  cases hit : p.interfaces[n]? with
  | none => rfl
  | some entry =>
    obtain ⟨num,⟨byte⟩,ds⟩ := entry
    obtain ⟨r,s,t,i,_,plan⟩ := bound.recorded.groups n {number := num,byte} ds hit
    obtain ⟨rows,stop,doc⟩ := Document.exists text
    have rowAt : rows[n-1]? = some r := by rw [←doc.all]; simpa using i
    have bad : needsFrameImports text := by
      unfold needsFrameImports
      refine doc.any_iff.mpr ⟨r,List.mem_of_getElem? rowAt,?_⟩
      rcases plan.group.2 with ⟨numeric,_⟩ | ⟨code,_⟩ | ⟨iface,_⟩
      · simp [numeric]
      · unfold ViveProofs.CoreSyntax.Headers.codeHead at code
        simp [code]
      · simp [iface]
    rw [raw] at bad
    contradiction

theorem Original.prepared (h : direct text) (cached : prepareFrame text file families exports types codes = .ok p) :
    Original (some p) := by
  have raw : needsFrameImports text = false := by simpa using (Bool.and_eq_true_iff.mp h).1
  rcases ViveProofs.CoreSyntax.Headers.prepareFrame_iff.mp cached with ⟨_,bound⟩ | ⟨e,_,expanded,_⟩
  · exact .ofHeaders raw bound
  · rw [expand_original raw] at expanded
    cases expanded

end ViveProofs.CoreSyntax.File

