-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.States

/-! A length test in a C dispatch reads the exact input descriptor
    when the checked source retains it on every path to the guard. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}

variable {f : Member p unit.definitions} {projection : Option (ViewC.Projection.Body cfg f)}

theorem viewRetained (cur : Current im notes policy scope m f start pc s cs loc projection) (reads : Available f v) :
    ∃ i d, C.Views.view? f.worker.vars v = some i ∧ C.Views.readView cs i = some d ∧ Range.extent start i = d.len.toNat ∧
      ∃ v, Encodes d v ∧ Backed m v := by
  cases reads with
  | @input i bound given kept =>
    obtain ⟨args,input,eq⟩ := cur.received
    obtain ⟨d,source⟩ := viewInput input given
    have same := kept.kept (cur.history.preserves kept) (kept.seed (.head [])) f.found
    have valid : i < args.size := (Array.getElem?_eq_some_iff.mp (Workers.live_cell source)).1
    have steady := same
    rw [eq,entrySlots_arg valid] at same
    have before : liveAt s i = .ok (.byteView d) := by simpa only [liveAt,same] using source
    have read : readByteView s i = .ok d := by simp [readByteView,before,bind,Except.bind,pure,Except.pure]
    have projectedRead : readByteView (representedBy projection s) i = .ok d := by
      cases projection with
      | none => exact read
      | some _ => exact WordDemand.project_view _ read
    obtain ⟨desc,view,enc,ready⟩ := cur.storage.view projectedRead
    refine ⟨i,desc,bound,view,?_,_,enc,ready⟩
    rw [←Range.extent_eq steady,enc.length]
    simp [Range.extent,OwnerHeaders.header,OwnerHeaders.tag,before,Except.toOption]

theorem lengthRetained (cur : Current im notes policy scope m f start pc s cs loc projection) (reads : Available f v) :
    ∃ i n, C.Views.view? f.worker.vars v = some i ∧ Workers.WordVal (C.Views.lookup f.worker.vars cs) (C.Views.Tiling.extent v) n ∧
      Range.extent start i = n.toNat := by
  obtain ⟨i,d,bound,view,extent,_⟩ := viewRetained cur reads
  have present : C.Views.getView f.worker.vars cs v = some d := by simp [C.Views.getView,bound,view]
  exact ⟨i,_,bound,sizeField present,extent⟩

theorem lengthAvailable (cur : Current im notes policy scope m f start pc s cs loc projection) (reads : Available f v) :
    ∃ n, Workers.WordVal (C.Views.lookup f.worker.vars cs) (C.Views.Tiling.extent v) n := by
  obtain ⟨_,n,_,h,_⟩ := lengthRetained cur reads
  exact ⟨n,h⟩

end ViveProofs.Renderer.Views.Group
