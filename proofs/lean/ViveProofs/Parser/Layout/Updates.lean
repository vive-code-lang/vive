-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Origin
import ViveProofs.Parser.Layout.Provenance

/-! All saved indices and field assignments use the sites of the authored
    receiver, labels and operands. This holds for any selected spans. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface
namespace Updates
open Frame.Logical.Updates

private theorem anchored (h : Sites p ts.toList) (ne : 0 < ts.size) (i) : p (tokenAt ts i).toSite := by
  unfold tokenAt
  split
  · rename_i live
    simpa only [getElem!_pos ts i live] using h.item live
  · exact h.last ne

theorem captured (h : Sites p ts.toList) (ne : 0 < ts.size) (head : Sites p dest.toList)
    (prior : Sites p out.toList) (target indices) :
    let pair := capture ts target dest out indices
    Sites p pair.1.toList ∧ Sites p pair.2.toList := by
  induction indices generalizing target dest out with
  | nil => simp [capture,head,prior,-Array.toList_extract,h.extract]
  | cons index more ih =>
    rw [capture]
    apply ih <;> simp [head,prior,-Array.toList_extract,h.extract,anchored h ne]

theorem assigned (made : assign path ts dest out checked fields = .ok result)
    (h : Sites p ts.toList) (ne : 0 < ts.size) (head : Sites p dest.toList)
    (prior : Sites p out.toList) : Sites p result.toList := by
  induction fields generalizing out with
  | nil => simpa [assign] using Except.ok.inj made ▸ prior
  | cons first more ih =>
    obtain ⟨pos,value⟩ := first
    rw [assign,bind_result] at made
    obtain ⟨row,emitted,rest⟩ := made
    have key := anchored h ne pos
    have body := (Emission.emit_iff.mp emitted).sites
      (p:=p) (by cases checked <;> simp [head,-Array.toList_extract,h.extract,key]) (by simp; omega)
    apply ih rest
    split <;> simp [prior,body,key]

private theorem scanned (made : scan path ts i copied out = .ok result)
    (h : Sites p ts.toList) (prior : Sites p out.toList) : Sites p result.toList := by
  rw [scan] at made
  split at made
  · rename_i live
    have here : p ts[i]!.toSite := by
      simpa only [getElem!_pos ts i live] using h.item live
    split at made
    · apply scanned made h
      split <;> simp [prior,-Array.toList_extract,h.extract,here,anchored h (by omega)]
    · split at made
      · dsimp only at made
        split at made
        · contradiction
        · rename_i target indices args c _
          have both := fun stop => captured h (by omega) (dest:=#[]) Sites.nil
            (out:=out ++ ts.extract copied stop)
            (by simp [prior,-Array.toList_extract,h.extract]) target indices
          apply scanned made h
          split <;> simp [both,-Array.toList_extract,h.extract,here]
      · split at made
        · apply scanned made h
          simp [Emission.updated,Emission.ordinary_sites,prior,-Array.toList_extract,h.extract,here]
        · split at made
          · split at made
            · contradiction
            · rename_i fields c _
              have ne : 0 < ts.size := by omega
              have both := captured h ne (dest:=#[]) Sites.nil (out:=out ++ ts.extract copied i)
                (by simp [prior,-Array.toList_extract,h.extract]) fields.target fields.indices
              dsimp only at made
              rw [bind_result] at made
              obtain ⟨_,fields,tail⟩ := made
              exact scanned tail h (assigned fields h ne both.1 both.2)
          · exact scanned made h prior
  · rw [←Except.ok.inj made]
    split <;> simp [h,prior,-Array.toList_extract,h.extract]
termination_by ts.size-i

theorem sites (made : expand path ts = .ok result) (h : Sites p ts.toList) : Sites p result.toList :=
  scanned made h Sites.nil

end Updates

theorem WrittenBody.sites (h : WrittenBody path ts codes result) (ne : 0 < ts.size) (src : Sites p ts.toList) :
    Sites p result.toList := by
  obtain ⟨_,braced,written⟩ := h
  obtain ⟨_,folded,updated⟩ := normalized.mp written
  exact Updates.sites updated (folded.sites (braced.sites ne src) Sites.nil)

end ViveProofs.Parser.Layout
