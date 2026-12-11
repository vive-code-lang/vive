-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Snapshot.Roots
import ViveProofs.Diagnostics.Captured.Binding

/-! Each physical Core document reaches the parser with its original rows and header cache, including in a mixed closure. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Capture
open Vive.Source
open Returned

open ViveProofs.Diagnostics.Captured (Reads Textual)

def Unique (docs : Texts) := (docs.map Prod.fst).Nodup

theorem Unique.same (h : Unique docs) (a : (key,left) ∈ docs) (b : (key,right) ∈ docs) : left = right := by
  have keys : docs.Pairwise (fun x y => (x.1 == y.1) = false) := by simpa [Unique,List.Nodup,List.pairwise_map] using h
  have x : (Std.HashMap.ofList docs)[key]? = some left := Std.HashMap.getElem?_ofList_of_mem (k' := key) (by simp) keys a
  have y : (Std.HashMap.ofList docs)[key]? = some right := Std.HashMap.getElem?_ofList_of_mem (k' := key) (by simp) keys b
  exact Option.some.inj (x.symm.trans y)

theorem physical_input (h : CoreSyntax.File.standalone text) : ¬rich text := by
  simp only [CoreSyntax.File.standalone,Bool.and_eq_true,Bool.not_eq_true'] at h
  have mod_ := h.1.1
  simp [Vive.Surface.Frame.isModule] at mod_
  simp [rich,mod_.1,h.1.2]

theorem Metadata.reads (h : Metadata frames out) {key : String}
    (unique : Unique out.texts) (unused : frames[key]? = none) (member : (key,value) ∈ out.texts)
    (fmt : CoreSyntax.File.standalone value) : Reads out key := by
  rcases h.mapped key with prior | ⟨src,hit,enabled⟩
  · obtain ⟨a,b⟩ := Prod.mk.inj prior
    exact ⟨a.trans unused,b⟩
  · rw [unique.same hit member] at enabled
    exact (physical_input fmt enabled).elim

/-- A loaded file in the physical Core profile has its original
    source body even when other units use framed declarations. -/
theorem textual {key : String} (ok : Returned (Vive.Source.loadRoots ps texts choices frames seed name types) u files v)
    (absent : frames[key]? = none) (member : (key,text) ∈ files.texts) (raw : CoreSyntax.File.standalone text) :
    Textual files key text := by
  obtain ⟨first,_,load,finish⟩ := then_.mp ok
  have bind_ := (lifted.mp finish).1
  rw [Captured.bound bind_] at member
  obtain ⟨_,_,_,ready,meta⟩ := capture_all load
  have reader := meta.reads ready.unique absent member raw
  have direct : Captured.native first.texts key := by
    intro t seen
    rw [Unique.same ready.unique seen member]
    exact (Bool.and_eq_true_iff.mp raw).2
  exact Captured.binding_preserves direct reader (by simp [meta.prepared,CoreSyntax.File.Original.none]) raw bind_

end Capture

end ViveProofs.Diagnostics.Editor
