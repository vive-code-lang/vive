-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.States

/-! A length test in a C dispatch reads the exact input descriptor
    when the checked source retains it on every path to the guard. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
variable {p : Checked} {unit : C.TranslationUnit} {cfg : Fields p root} {im : Image p root sym unit cfg}

theorem lengthRetained (cur : Current im notes policy scope m f start pc s cs loc) (reads : Available f v) :
    ∃ i n, C.Views.view? f.worker.vars v = some i ∧ Workers.WordVal (C.Views.lookup f.worker.vars cs) (C.Views.Tiling.extent v) n ∧
      Range.extent start i = n.toNat := by
  cases reads with
  | @input i bound given kept =>
    obtain ⟨args,input,eq⟩ := cur.received
    obtain ⟨d,source⟩ := viewInput input given
    have same := kept.kept (Provider.History.lift cur.history) (kept.seed (.head [])) f.found
    have valid : i < args.size := (Array.getElem?_eq_some_iff.mp (Workers.live_cell source)).1
    have steady := same
    rw [eq,entrySlots,Array.getElem?_append_left valid] at same
    have before : liveAt s i = .ok (.byteView d) := by simpa only [liveAt,same] using source
    have read : readByteView s i = .ok d := by simp [readByteView,before,bind,Except.bind,pure,Except.pure]
    obtain ⟨desc,view,enc,_⟩ := cur.storage.view read
    have present : C.Views.getView f.worker.vars cs v = some desc := by simp [C.Views.getView,bound,view]
    refine ⟨i,_,bound,sizeField present,?_⟩
    rw [←Range.extent_eq steady,enc.length]
    simp [Range.extent,OwnerHeaders.header,OwnerHeaders.tag,before,Except.toOption]

theorem lengthAvailable (cur : Current im notes policy scope m f start pc s cs loc) (reads : Available f v) :
    ∃ n, Workers.WordVal (C.Views.lookup f.worker.vars cs) (C.Views.Tiling.extent v) n := by
  obtain ⟨_,n,_,h,_⟩ := lengthRetained cur reads
  exact ⟨n,h⟩

end ViveProofs.Renderer.Views.Group
