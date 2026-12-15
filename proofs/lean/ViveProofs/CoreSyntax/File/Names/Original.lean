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
    have bad : needsFrameImports text := by
      obtain ⟨r,m,head⟩ := doc.any_iff.mp h
      unfold needsFrameImports
      exact doc.any_iff.mpr ⟨r,m,by simp [head]⟩
    rw [raw] at bad
    contradiction
  · rfl

theorem Original.ofHeaders (raw : needsFrameImports text = false)
    (bound : ViveProofs.CoreSyntax.Headers.Bound text file exports types locate p codes) : Original (some p) := by
  refine ⟨bound.unexpanded,?_,?_⟩
  · intro n
    change p.headers[n]? = Option.none
    cases hit : p.headers[n]? with
    | none => rfl
    | some header =>
      obtain ⟨_,r,_,_,i,_,top,head,_⟩ := bound.logical_origin hit
      obtain ⟨rows,stop,doc⟩ := Document.exists text
      have rowAt : rows[n-1]? = some r := by rw [←doc.all]; simpa using i
      have bad : needsFrameImports text := by
        unfold Bodies.logicalHead at head
        unfold needsFrameImports
        exact doc.any_iff.mpr ⟨r,List.mem_of_getElem? rowAt,by simp [top,head]⟩
      rw [raw] at bad
      contradiction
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
      have collections : RowHead.anyWord (Headers.Head.read r.slice).bare ["codes","table","map"] =
          (codesHead r.slice || Headers.numericTableHead r.slice || Headers.mapHead r.slice) := by
        simp only [RowHead.anyWord,Bool.or_false,Bool.or_assoc]
        rfl
      simp only [plan.group.1,Bool.true_and,collections]
      rcases plan.group.2 with ⟨mapped,_⟩ | ⟨numeric,_⟩ | ⟨code,_⟩ | ⟨iface,_⟩ | ⟨sig,_⟩
      · simp [mapped]
      · simp [numeric]
      · unfold ViveProofs.CoreSyntax.Headers.codeHead at code
        simp [code]
      · simp [iface]
      · simp [Vive.Source.Bodies.isHeaderDirective,sig]
    rw [raw] at bad
    contradiction

theorem Original.ofPhysical (raw : needsFrameImports text = false)
    (cached : prepareFrame text file families exports types codes = .ok p) :
    Original (some p) := by
  rcases ViveProofs.CoreSyntax.Headers.prepareFrame_iff.mp cached with ⟨_,bound⟩ | ⟨e,_,expanded,_⟩
  · exact .ofHeaders raw bound
  · rw [expand_original raw] at expanded
    cases expanded

theorem Original.prepared (h : direct text) (cached : prepareFrame text file families exports types codes = .ok p) :
    Original (some p) :=
  .ofPhysical (by simpa using (Bool.and_eq_true_iff.mp h).1) cached

end ViveProofs.CoreSyntax.File

