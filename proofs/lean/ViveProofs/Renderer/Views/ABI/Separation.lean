-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.ABI.Writes
import ViveProofs.Renderer.Views.Effects

/-! Convert the interval checks on integer addresses into separation
    of physical heap coordinates. The same allocation may contain
    byte inputs and result word objects in disjoint subranges. -/
namespace ViveProofs.Renderer.Views.ABI
open Vive.C.Views Public
open Vive.Core.Reference (Memory)
open Vive.Core.Reference.Interleaving (Confined)
variable {h : Caller} {w : Wrapper} {p : Location} {v u : Region}
variable {m final : Memory}

def Caller.base (h : Caller) : Region → Option Location
  | .view i _ => (h.view i).data
  | .result i => h.results i

def Caller.coord (h : Caller) (r : Region) (i : Nat) := (h.base r).map (·.plus i)

private theorem number (ptr : h.base v = some p) :
    (v.range h.addresses).base = p.address h.bases := by
  cases v <;> simp [Caller.base] at ptr
  all_goals simp [Region.range,Caller.addresses,Descriptor.address,Vive.Core.ByteRanges.resultAt,ptr]

theorem coordinate (fit : (v.range h.addresses).fits) (inside : i < (v.range h.addresses).size.toNat)
    (addr : h.coord v i = some p) : (p.address h.bases).toNat = (v.range h.addresses).base.toNat + i := by
  obtain ⟨loc,ptr,rfl⟩ := Option.map_eq_some'.mp addr
  have cap := (v.range h.addresses).size.toNat_lt
  have bounded : (v.range h.addresses).base.toNat+i < UInt64.size := by
    rcases fit with zero | ok
    · rw [zero] at inside; simp at inside
    · omega
  rw [number ptr] at bounded ⊢
  have eq : (loc.plus i).address h.bases = loc.address h.bases + i.toUInt64 := by
    simp [Location.plus,Location.address,UInt64.add_assoc]
  rw [eq,UInt64.toNat_add]
  simp only [UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le inside (Nat.le_of_lt cap)),Nat.mod_eq_of_lt bounded]

theorem exclusive (adm : Admitted h.addresses w.regions) (left : v ∈ w.regions) (right : u ∈ w.regions)
    (write : v.writable) (hi : i < (v.range h.addresses).size.toNat) (hj : j < (u.range h.addresses).size.toNat)
    (a : h.coord v i = some p) (b : h.coord u j = some p) : v = u ∧ i = j := by
  have eq := (coordinate (adm.fits _ left) hi a).symm.trans (coordinate (adm.fits _ right) hj b)
  by_cases same : v = u
  · subst u
    exact ⟨rfl,Nat.add_left_cancel eq⟩
  · exact (adm.address_ne left right same write _ _ hi hj eq).elim

theorem resultIn (mode : w.byValue = false) (bound : i < w.outputs.length) : Region.result i ∈ w.regions := by
  simp [Wrapper.regions,regions,mode,bound]

theorem separate (adm : Admitted h.addresses w.regions) (mode : w.byValue = false)
    (ready : Objects h w.outputs.length heap) : Separate h (positions w.outputs.length) := by
  intro k hk j hj equal
  obtain ⟨p,ptr,_⟩ := ready k hk
  obtain ⟨a,ax⟩ := position_iff.mp hk
  obtain ⟨b,bx⟩ := position_iff.mp hj
  obtain ⟨same,byte⟩ := exclusive adm (resultIn mode a) (resultIn mode b) rfl ax bx ptr (equal.symm.trans ptr)
  exact Prod.ext (Region.result.inj same) byte

theorem after (foot : Confined rights m final) : p.live final.regions ↔ p.live m.regions := by
  simp only [Location.live,foot.count,foot.stored_extent]

theorem Objects.after (ready : Objects h n m.regions) (foot : Confined rights m final) : Objects h n final.regions := by
  intro k member
  obtain ⟨p,ptr,live⟩ := ready k member
  exact ⟨p,ptr,(ABI.after foot).mpr live⟩

theorem kept (foot : Confined rights m final) (outside : ¬ rights p.region p.offset) :
    p.load? final.regions = p.load? m.regions := by
  unfold Location.load?
  simp only [after foot]
  split <;> try rfl
  rw [Vive.Core.Reference.Library.Bytes.data_read,Vive.Core.Reference.Library.Bytes.data_read]
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  have eq : final.regions[p.region]!.data[p.offset]? = m.regions[p.region]!.data[p.offset]? := foot.outside _ _ outside
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at eq
  rw [eq]

end ViveProofs.Renderer.Views.ABI
