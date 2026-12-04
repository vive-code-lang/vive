-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Views.Copy.Bytes
import ViveProofs.Renderer.Views.Pointers

/-! Backing follows the descriptor's allocation through element
    stores. Size alone is sufficient for the next physical transfer. -/
namespace ViveProofs.Renderer.Views.ByteCopy
open Vive C.Views C.Views.Copy

def Lives (d : Descriptor) (heap : Heap) (count : UInt64) :=
  ∀ i : UInt64, i.toNat < count.toNat → ∃ p, d.at? i = some p ∧ p.live heap

def Holds (j : Job) (heap : Heap) := Lives j.input heap j.count ∧ Lives j.output heap j.count

theorem lives (enc : Encodes d v) (ok : Backed m v) (short : n ≤ d.len) : Lives d m.regions n := by
  intro i lt
  have stop := UInt64.le_iff_toNat_le.mp short
  have small := Nat.lt_of_lt_of_le lt (enc.length ▸ stop)
  have valid := Backed.live ok small
  exact ⟨_,enc.position small,valid.1,Nat.lt_of_lt_of_le (Nat.add_lt_add_left small _) valid.2.1⟩

private theorem put_size (m : Heap) (p : Location) (b : UInt8) : (p.put m b).size = m.size := by
  simp [Location.put]

private theorem put_extent (m : Heap) (p : Location) (b : UInt8) (i : Nat) (lt : p.region < m.size) :
    (p.put m b)[i]!.size = m[i]!.size := by
  by_cases same : p.region=i
  · subst i
    simp [Location.put,ByteArray.size,ByteArray.set!,lt,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  · simp [Location.put,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,same]

theorem live_iff {dst : Descriptor} (write : dst.store? m j b = some out) (p : Location) : p.live out ↔ p.live m := by
  obtain ⟨pos,_,store⟩ := Option.bind_eq_some.mp write
  unfold Location.store? at store
  split at store
  · rename_i ok
    cases Option.some.inj store
    simp only [Location.live,put_size,put_extent _ _ _ _ ok.1]
  · contradiction

theorem Lives.store {dst : Descriptor} (h : Lives d m n) (write : dst.store? m j b = some out) : Lives d out n := by
  intro i lt
  obtain ⟨p,ptr,live⟩ := h i lt
  exact ⟨p,ptr,(live_iff write p).mpr live⟩

theorem Holds.next (ready : Holds j m) (small : i.toNat < j.count.toNat) :
    ∃ b out, j.input.load? m i = some b ∧ j.output.store? m i b = some out ∧ Holds j out := by
  obtain ⟨src,r,ri⟩ := ready.1 i small
  obtain ⟨dst,w,wi⟩ := ready.2 i small
  let b := m[src.region]![src.offset]!
  have read : j.input.load? m i = some b := by simp [Descriptor.load?,r,Location.load?,ri,b]
  have write : j.output.store? m i b = some (dst.put m b) := by simp [Descriptor.store?,w,Location.store?,wi]
  exact ⟨_,_,read,write,ready.1.store write,ready.2.store write⟩

private theorem finish {st : Payload} (ready : Holds j st.heap) (i k : Nat) (room : i+k ≤ j.count.toNat) :
    ∃ out, j.bytes i.toUInt64 k st = some out := by
  induction k generalizing st i with
  | zero => exact ⟨st,rfl⟩
  | succ n ih =>
    have fit := UInt64.toNat_lt j.count
    have lt : i.toUInt64.toNat < j.count.toNat := by change i % 2^64 < _; omega
    obtain ⟨b,m,read,write,ok⟩ := ready.next lt
    obtain ⟨out,last⟩ := ih (st:=⟨m,some b⟩) ok (i+1) (by omega)
    refine ⟨out,?_⟩
    simpa [Job.bytes,read,write] using last

theorem Holds.copy (ready : Holds j heap) : ∃ out, j.copy heap = some out ∧ Sequence j 0 j.count.toNat heap out.heap := by
  obtain ⟨out,done⟩ := finish (st:=⟨heap,none⟩) ready 0 j.count.toNat (by simp)
  exact ⟨out,done,sequence done⟩

end ViveProofs.Renderer.Views.ByteCopy
