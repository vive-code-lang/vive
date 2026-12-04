-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Providers.Outputs

/-! Restoration keeps all other cells, descriptors and loans. Repeated
    value arguments have the same origin and addressed results are
    disjoint, so the last Core occurrence agrees with its C object. -/
namespace ViveProofs.Renderer.Views.Providers
open Vive Core Core.Reference Native.ViewC.Providers
open Core.Native.ScalarC.Hosted (ports Port Writes produce)
open SlotTransfer (actuals)
open FrameOccupancy.Composition (Inputs)
open C.Views.Provider (cells loaded)
open C.Views.Call (Route)
variable {p : Checked} {ds texts : List String} {f : Native.ViewC.Group.Member p texts}
  {s : Slots} {c : C.Views.Slots} {m : Memory} {i j : Nat} {r : Route}
variable (b : Binding reg ds f loc q xs y n)

abbrev edits (s : Slots) (r : C.Scalar.Foreign.Reply) := SlotTransfer.restored s xs (result b s r)
abbrev updated (c : C.Views.Slots) (store : C.Scalar.Store) := C.Views.Call.restore c (remote b store) b.routes

private theorem present (h : s[j]? = some (some v)) : s[j]! = some v := by
  rw [CallInventory.value_eq_join,h]
  rfl

private theorem write_at (room : i < c.size) :
    (updated b c store)[i]? = some (match writtenRoute b.routes i with
      | none => c[i]
      | some (_,j) => (remote b store)[j]!) := by
  simp only [updated,C.Views.Call.restore,Array.getElem?_ofFn,room,dif_pos]
  change some (match writtenRoute b.routes i with
      | some (_,j) => (remote b store)[j]!
      | none => c[i]) = _
  cases writtenRoute b.routes i <;> rfl

private theorem route (id_ : xs[j]? = some i) : ∃ r, b.routes[j]? = some r ∧ r.slot = i := by
  rw [←b.copies.1,List.getElem?_map] at id_
  exact Option.map_eq_some'.mp id_

private theorem stays (away : i ∉ xs) : writtenRoute b.routes i = none := by
  unfold writtenRoute
  apply List.find?_eq_none.mpr
  rintro ⟨r,j⟩ mem hit
  have slot := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).1
  have used := source_slot b (List.mem_zipIdx_iff_getElem?.mp mem)
  exact away (slot ▸ List.mem_of_getElem? used)

theorem confined (c : C.Views.Slots) : Group.Within (footprint vars (updated b c store)) (footprint vars c) := by
  rintro a off ⟨i,d,form,got,use_⟩
  have inside : i < c.size := by simpa [updated,C.Views.Call.restore] using (Array.getElem?_eq_some_iff.mp got).1
  rw [write_at b inside] at got
  split at got
  · exact ⟨i,d,form,by simpa [inside] using got,use_⟩
  · rename_i r j found
    have mem := List.mem_of_find?_eq_some (show b.routes.zipIdx.find? _ = some (r,j) from found)
    exact (no_view b (List.snd_lt_of_mem_zipIdx mem) (Option.some.inj got)).elim

variable (st : FrameStore f.worker m s c) (out : Posted b s resp store)
include st out

theorem restored : FrameStore f.worker m (edits b s resp) (updated b c store) := by
  have width : (edits b s resp).size = s.size := by simp [edits,SlotTransfer.restored,restoreArgs_size,moveArgs_size]
  refine ⟨by rw [width]; exact st.width,by simpa [updated,C.Views.Call.restore] using st.size,?_⟩
  intro i v have_ need
  have bounds : i < s.size := width ▸ (Array.getElem?_eq_some_iff.mp have_).1
  by_cases asked : i ∈ xs
  · obtain ⟨j,pos,saved⟩ := SlotTransfer.received (out := result b s resp) asked bounds
    obtain ⟨r,rpos,rfl⟩ := route b pos
    have room : r.slot < c.size := by rw [st.size]; exact (copies_at b rpos).2.1
    rw [write_at b room]
    have jx : j < (result b s resp).size := by rw [size b]; exact (List.getElem?_eq_some_iff.mp rpos).1
    rw [edits,saved jx] at have_
    obtain ⟨port,ps⟩ := port_of b rpos
    have both := (copies_at b rpos).2.2
    by_cases send : r.writes
    · rw [if_pos send] at both
      rw [both]
      obtain ⟨x,rfl,yes⟩ := output_at b out ps (present have_)
      exact ⟨_,congrArg some yes,.word⟩
    · rw [if_neg send,ps] at both
      rw [both.1]
      have prev := input_returned b ps (present have_) both.2
      rw [CallInventory.value_eq_join,SlotTransfer.actuals_slot pos bounds,Array.getElem?_eq_getElem bounds] at prev
      have hit : s[r.slot]? = some (some v) := by simpa [bounds] using prev
      simpa [room] using st.paired hit need
  · rw [edits,SlotTransfer.outside asked] at have_
    obtain ⟨u,seen,ok⟩ := st.paired have_ need
    have room := (Array.getElem?_eq_some_iff.mp seen).1
    rw [write_at b room,stays b asked]
    exact ⟨u,by simpa [room] using seen,ok⟩

end ViveProofs.Renderer.Views.Providers
