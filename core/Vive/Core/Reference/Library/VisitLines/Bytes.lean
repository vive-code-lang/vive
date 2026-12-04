-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VisitLines.Range
import Vive.Core.Reference.Library.Bytes.Model
import Vive.Core.Reference.ByteOrigin.Descent

/-! Tie scanner offsets to the actual backing region. Empty
    lines retain the C scanner’s cursor address. Each part
    uses the same region, and its bytes are exactly the
    corresponding contiguous slice of the parent. -/
namespace Vive.Core.Reference.Library.VisitLines

open ByteOrigin (Within)
open Interleaving (valid)
open Library.Bytes (byte Backed)

def contents (m : Memory) (v : ByteView) := (List.range v.length).map (byte m v)
def regions (m : Memory) (parent : ByteView) := windows (contents m parent)
def views (m : Memory) (parent : ByteView) := (regions m parent).map (Window.view parent)

@[simp] theorem length : (contents m v).length = v.length := by simp [contents]

theorem get (h : i < v.length) : (contents m v)[i]? = some (byte m v i) := by
  simp [contents,List.getElem?_map,h]

theorem within (h : w ∈ regions m p) : Within p (w.view p) := by
  obtain ⟨a,b,c⟩ := Window.extent h (length (v := p) (m := m))
  exact ⟨a,b,c⟩

theorem backed (h : Backed m p) (v : ByteView) (hit : v ∈ views m p) : valid m v := by
  obtain ⟨w,present,rfl⟩ := List.mem_map.mp hit
  rcases h with zero|ok
  · simp [regions,contents,zero,windows,scan] at present
  exact (within present).backed ok

theorem selected (h : w ∈ regions m p) :
    contents m (w.view p) = ((contents m p).drop w.first).take w.count := by
  have fit := (within h).upper
  simp only [Window.view] at fit
  apply List.ext_getElem?
  intro i
  by_cases read : i < w.count
  · have bound : w.first+i < p.length := by omega
    rw [get (v := w.view p) read,List.getElem?_take,List.getElem?_drop,if_pos read,get bound]
    simp [byte,Window.view,Nat.add_assoc]
  rw [List.getElem?_eq_none (by simp [Window.view]; omega),List.getElem?_take,if_neg read]

theorem no_lf (h : w ∈ regions m p) : lf ∉ contents m (w.view p) := by
  rw [selected h]
  exact ((split _).range h).plain

theorem empty : views m v = [] ↔ v.length = 0 := by
  simp [views,regions,(split _).no_calls,contents]

end Vive.Core.Reference.Library.VisitLines
