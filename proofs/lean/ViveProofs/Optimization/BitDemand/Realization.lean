-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Lowered

/-! For a view into an external region, a selected field result is attainable at the same raw program point with another backing array. Reference histories quantify over that array at each step, so their range and occupancy facts apply to the selected execution. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open Reference
open Renderer.ByteIO (fetch)
open Renderer.ByteAccess.Demand (octet value_past value_lane eq_of_octets octet_and)

private def byte (l : ByteLayout) (x : UInt64) (lane : Nat) := (x >>> (l.shiftAt lane).toUInt64).toUInt8

private def realize (r : Nat) (v : ByteView) (i : Nat) (l : ByteLayout) (x : UInt64) : Memory :=
  let offset := v.start+i
  let data : ByteArray := ⟨Array.ofFn (fun j : Fin (offset+l.bytes) => byte l x (j.val-offset))⟩
  {regions := Array.replicate (r+1) data}

private theorem lane (v : ByteView) (i : Nat) (l : ByteLayout) (x : UInt64) (stored : v.region = .stored r) (hi : j < l.bytes) :
    fetch v (realize r v i l x) i j = byte l x j := by
  have room : v.start+i+j < v.start+i+l.bytes := by omega
  have rep (b : ByteArray) : (Array.replicate (r+1) b)[v.region]! = b := by
    rw [stored,ByteRegion.get_stored]
    simp [getElem!_def]
  unfold fetch realize
  simp only [rep]
  have contents (xs : Array UInt8) (k : Nat) (hk : k < xs.size) : (ByteArray.mk xs)[k]! = xs[k] := by
    rw [getElem!_pos (ByteArray.mk xs) k hk]
    rfl
  rw [contents _ _ (by simp [room]),Array.getElem_ofFn]
  simp; congr 1; omega

private theorem readback (v : ByteView) (i : Nat) (l : ByteLayout) (x : UInt64)
    (stored : v.region = .stored r) (high : ∀ j < 8, l.bytes ≤ j → octet x j = 0) :
    v.wordAt (realize r v i l x) i l = x := by
  apply eq_of_octets
  intro j hj
  by_cases lo : j < l.bytes
  · let addr := if l.bigEndian then l.bytes - 1 - j else j
    have inside : addr < l.bytes := by unfold addr; split <;> omega
    have eq : l.shiftAt addr = 8*j := by simp only [ByteLayout.shiftAt,addr]; split <;> omega
    rw [value_lane v _ _ _ lo]
    change fetch v _ _ addr = _
    rw [lane _ _ _ _ stored inside,byte,eq]
    rfl
  · rw [value_past _ _ _ _ hj (by omega),high _ hj (by omega)]

theorem attainable (v : ByteView) (i : Nat) (l : ByteLayout) (f : Vive.Core.BitDemand.Footprint) (m : Memory)
    (external : v.external) :
    ∃ alt, v.wordAt alt i l = project f (v.wordAt m i l) := by
  refine ⟨_,readback _ _ _ _ (ByteRegion.stored_get v.region external).symm (fun j hj out => ?_)⟩
  rw [project,octet_and,value_past _ _ _ _ hj out]
  simp

theorem explain (raw : runOp policy s m (.byteLoad dst source index l) = .ok out) (pick : Choice)
    (external : ∀ v, readByteView s source = .ok v → v.external) :
    ∃ alt, runOp policy s alt (.byteLoad dst source index l) =
      .ok {publish pick (.byteLoad dst source index l) out with mem := alt} := by
  obtain ⟨v,view,rest⟩ := Result.bind_ok raw
  obtain ⟨x,arg,_⟩ := Result.bind_ok rest
  obtain ⟨alt,loaded⟩ := attainable v x.toNat l (pick l) m (external v view)
  refine ⟨alt,?_⟩
  by_cases fail : v.length < x.toNat+l.bytes <;>
    simp [runOp,view,arg,fail,bind,Except.bind,pure,Except.pure] at raw ⊢ <;>
    cases raw <;> simp [publish,loadSite,loaded]
  exact (adjust_set s dst (pick l) _).symm

end ViveProofs.Optimization.BitDemand
