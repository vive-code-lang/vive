-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Snapshot.Roots
import ViveProofs.Diagnostics.Captured.Binding

/-! Each physical Core document reaches the parser with its lexical rows and header cache, including in a mixed closure. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Capture
open Vive.Source
open Returned

open ViveProofs.Diagnostics.Captured (Textual)

def Unique (docs : Texts) := (docs.map Prod.fst).Nodup

theorem Unique.same (h : Unique docs) (a : (key,left) ∈ docs) (b : (key,right) ∈ docs) : left = right := by
  have keys : docs.Pairwise (fun x y => (x.1 == y.1) = false) := by simpa [Unique,List.Nodup,List.pairwise_map] using h
  have x : (Std.HashMap.ofList docs)[key]? = some left := Std.HashMap.getElem?_ofList_of_mem (k' := key) (by simp) keys a
  have y : (Std.HashMap.ofList docs)[key]? = some right := Std.HashMap.getElem?_ofList_of_mem (k' := key) (by simp) keys b
  exact Option.some.inj (x.symm.trans y)

/-- A loaded file in the physical Core profile has its lexical
    source body even when other units use framed declarations. -/
theorem textual {key : String} (ok : Returned (Vive.Source.loadRoots ps texts choices seed name types) u files v)
    (member : (key,text) ∈ files.texts) (raw : CoreSyntax.File.direct text) :
    Textual files key text := by
  obtain ⟨first,_,load,finish⟩ := then_.mp ok
  have bind_ := (lifted.mp finish).1
  rw [Captured.bound bind_] at member
  obtain ⟨_,_,_,ready,view,meta⟩ := capture_all load
  have unique : Unique first.texts := by
    rw [Unique,view,rendered_keys]
    exact ready.unique
  have physical : Captured.PhysicalKey first.texts key := by
    intro t seen
    rw [Unique.same unique seen member]
    simpa using (Bool.and_eq_true_iff.mp raw).1
  refine ⟨raw,.inr ?_⟩
  exact Captured.binding_cache physical (by simp [meta,CoreSyntax.File.Original.none])
    Parser.Family.Lines.Projection.init bind_

end Capture

end ViveProofs.Diagnostics.Editor
