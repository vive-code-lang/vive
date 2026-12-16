-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Memory
import Vive.Core.CopyBytes.Fields

namespace ViveProofs.Concurrency.Locality
open Vive.Core Reference Interleaving

def cell (m : Memory) (r : ByteRegion) (i : Nat) := m.regions[r]!.data[i]?
def agrees (r : Addresses) (m n : Memory) := ∀ v i, r v i → cell m v i = cell n v i

/-- A call can repeat its result and all visible edits from any
    memory agreeing on its readable bytes. -/
structure Replays (r w : Addresses) (action : Memory → Memory → Prop) (m n : Memory) : Prop where
  effect : Confined w m n
  replay : ∀ s, agrees r m s → ∃ t, action s t ∧ Confined w s t ∧ agrees r n t

theorem Replays.same (ran : ∀ s, agrees r m s → a s s) : Replays r w a m m :=
  ⟨.refl,fun s h => ⟨s,ran s h,.refl,h⟩⟩

theorem Replays.bind (x : Replays r w a m n) (y : Replays r w b n k)
    (compose : ∀ s t u, a s t → b t u → c s u) : Replays r w c m k := by
  refine ⟨x.effect.trans y.effect,?_⟩
  intro s h
  obtain ⟨t,f,one,more⟩ := x.replay s h
  obtain ⟨u,g,two,done⟩ := y.replay t more
  exact ⟨u,compose s t u f g,one.trans two,done⟩

abbrev inside (x y : Addresses) := ∀ r i, x r i → y r i
abbrev apart (x y : Addresses) := ∀ r i, x r i → ¬ y r i

private theorem equal {m n : Memory} (count : m.regions.size = n.regions.size)
    (frame : m = {n with regions := m.regions}) (same : ∀ r i, cell m r i = cell n r i) : m = n := by
  have eq : m.regions = n.regions := by
    apply Array.ext count
    intro r hr hs
    have h : m.regions[r].data = n.regions[r].data := by
      apply Array.ext_getElem?
      intro i
      simpa [cell,ByteRegion.get_stored,getElem!_pos m.regions r hr,getElem!_pos n.regions r hs] using same (.stored r) i
    cases left : m.regions[r]; cases right : n.regions[r]
    rw [left,right] at h
    cases h; rfl
  rwa [eq] at frame

theorem Replays.exchange (x : Replays a u f m s) (y : Replays b v g s t)
    (left : inside u a) (right : inside v b) (ab : apart a v) (ba : apart b u) :
    ∃ z, g m z ∧ f z t := by
  obtain ⟨z,first,change,agreesY⟩ := y.replay m (fun r i h => x.effect.outside r i (ba r i h))
  obtain ⟨n,second,finish,agreesX⟩ := x.replay z (fun r i h => (change.outside r i (ab r i h)).symm)
  have eq : n = t := by
    apply equal (by rw [finish.count,change.count,y.effect.count,x.effect.count])
      (by rw [finish.frame,change.frame,y.effect.frame,x.effect.frame])
    intro r i
    by_cases l : u r i
    · exact (agreesX r i (left r i l)).symm.trans (y.effect.outside r i (ab r i (left r i l))).symm
    by_cases h : v r i
    · exact (finish.outside r i l).trans (agreesY r i (right r i h)).symm
    exact (finish.outside r i l).trans ((change.outside r i h).trans
      ((x.effect.outside r i l).symm.trans (y.effect.outside r i h).symm))
  exact ⟨z,first,eq ▸ second⟩

private theorem get (h : cell m r i = cell n r i) : m.regions[r]![i]! = n.regions[r]![i]! := by
  simp only [CopyBytes.data_read,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  exact congrArg (·.getD 0) h

theorem agrees.word (h : agrees r m n) (own : inside (covers v) r) (room : i + layout.bytes ≤ v.length) :
    v.wordAt m i layout = v.wordAt n i layout := by
  rw [CopyBytes.wordAt_eq,CopyBytes.wordAt_eq]
  apply List.foldl_rel (r:=Eq) rfl
  rintro k member _ _ rfl
  have hk := List.mem_range.mp member
  rw [get (h v.region (v.start+i+k) (own _ _ ⟨rfl,by omega,by omega⟩))]
private theorem painted (m : Memory) (v : ByteView) (ext : v.external) (pos : Nat) :
    cell (RepeatedStores.writeField v m j word layout) v.region pos =
      (cell m v.region pos).map (fun b => if v.start+j ≤ pos ∧ pos < v.start+j+layout.bytes
        then (word >>> (layout.shiftAt (pos-(v.start+j))).toUInt64).toUInt8 else b) := by
  simp only [cell,RepeatedStores.writeField,ByteRegion.modify]
  by_cases hit : v.region.valid m.regions
  · rw [ByteRegion.set_self hit ext,CopyBytes.write_at]
  · have off (data : ByteArray) : ¬v.region.valid (v.region.set m.regions data) := by simpa using hit
    simp only [getElem!_neg _ _ (off _),getElem!_neg _ _ hit]
    rfl

theorem agrees.store {word : UInt64} (h : agrees r m n) (ext : v.external) :
    agrees r (RepeatedStores.writeField v m j word layout) (RepeatedStores.writeField v n j word layout) := by
  intro region i own
  by_cases eq : region = v.region
  · subst region; rw [painted _ _ ext,painted _ _ ext,h _ _ own]
  · simpa only [cell,RepeatedStores.writeField,ByteRegion.modify,ByteRegion.set_other eq] using h region i own

theorem agrees.sameBytes (h : agrees r m n) (x : inside (covers v) r) (y : inside (covers w) r) :
    v.sameBytes w m = v.sameBytes w n := by
  by_cases size : v.length = w.length
  · unfold ByteView.sameBytes
    apply congrArg (fun z => (v.length == w.length) && v.length.all z)
    funext i hi
    rw [get (h _ (v.start+i) (x _ _ ⟨rfl,by omega,by omega⟩)),
      get (h _ (w.start+i) (y _ _ ⟨rfl,by omega,by omega⟩))]
  · simp [ByteView.sameBytes,beq_eq_false_iff_ne.mpr size]

end ViveProofs.Concurrency.Locality
