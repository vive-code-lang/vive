-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Copying.Allocations
import ViveProofs.Renderer.Views.Copy.Backing

/-! Link the byte map's ordered descriptor operations to the parsed
    disjoint helper. Separate regions of live arrays have disjoint
    flat addresses under the caller's placement. -/
namespace ViveProofs.Renderer.Views.ByteCopy
open Vive C.Views C.Views.Copy
open Renderer.Copying (Disjoint)
open Renderer.Copying.Allocations (Mirror Placement Walk Visit)
private abbrev pos := Renderer.Copying.Allocations.address
variable {b : Bases} {j : Job} {m : Heap} {p q : Location} {i : Nat} {len : UInt64}

def regions (b : Bases) (j : Job) : C.Copying.Ordered.Region :=
  ⟨j.count.toNat,(j.input.address b).toNat,(j.output.address b).toNat,false⟩

def Apart (j : Job) := ∀ (p q : Location), j.input.data = some p → j.output.data = some q →
  p.region ≠ q.region ∨ p.offset+j.count.toNat ≤ q.offset ∨ q.offset+j.count.toNat ≤ p.offset

private theorem exact_ (h : i < len.toNat) : i.toUInt64.toNat = i :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h len.toNat_lt)

private theorem addressOf {d : Descriptor} (holds : d.data = some p) (hi : i < len.toNat) :
    d.at? i.toUInt64 = some (p.plus i) := by
  simp only [Descriptor.at?,holds,Option.map,exact_ hi]

private theorem start (h : Lives d m len) (nonempty : 0 < len.toNat) : ∃ p, d.data = some p ∧ p.live m := by
  obtain ⟨p,at_,ok⟩ := h 0 nonempty
  refine ⟨p,?_,ok⟩
  simpa [Descriptor.at?,Location.plus] using at_

private theorem atByte (h : Lives d m len) (anchor : d.data = some p) (hi : i < len.toNat) : (p.plus i).live m := by
  obtain ⟨q,got,ok⟩ := h i.toUInt64 (by rw [exact_ hi]; exact hi)
  rw [addressOf anchor hi] at got
  exact Option.some.inj got ▸ ok

private theorem site (space : Placement b m) (h : Lives d m len) (hi : i < len.toNat) :
    ∃ p, d.at? i.toUInt64 = some p ∧ pos b p = (d.address b).toNat+i := by
  obtain ⟨p,base,live⟩ := start h (by omega)
  refine ⟨p.plus i,addressOf base hi,?_⟩
  simp [pos,Descriptor.address,base,space.exact live]

theorem disjoint (space : Placement b m) (uses : Holds j m) (apart : Apart j) :
    Disjoint j.count.toNat (j.input.address b).toNat (j.output.address b).toNat := by
  unfold Disjoint
  by_cases none_ : j.count.toNat = 0
  · omega
  obtain ⟨p,lp,hp⟩ := start uses.1 (by omega)
  obtain ⟨q,lq,hq⟩ := start uses.2 (by omega)
  simp only [Descriptor.address,lp,lq,Option.map,Option.getD,space.exact hp,space.exact hq]
  let u := pos b p
  let v := pos b q
  change u+j.count.toNat ≤ v ∨ v+j.count.toNat ≤ u
  by_cases h : u+j.count.toNat ≤ v ∨ v+j.count.toNat ≤ u
  · exact h
  let i := v-u
  let k := u-v
  have src : i < j.count.toNat := by omega
  have dst : k < j.count.toNat := by omega
  have eq : pos b (p.plus i) = pos b (q.plus k) := by
    simp only [pos,Renderer.Copying.Allocations.address_plus]
    change u+i = v+k
    omega
  have same := space.unique _ _ (atByte uses.1 lp src) (atByte uses.2 lq dst) eq
  have bank := congrArg Location.region same
  change p.region = q.region at bank
  have off : p.offset+i = q.offset+k := congrArg Location.offset same
  have separate := apart p q lp lq
  omega

theorem walk (space : Placement b m) (live : Holds j m) (h : Sequence j i k heap out) (le : i+k ≤ j.count.toNat) :
    Walk b (regions b j) i k heap out := by
  induction h with
  | done => exact .stop
  | @next h v m' x k out load store more ih =>
    have small : x < j.count.toNat := by omega
    obtain ⟨_,src,ha⟩ := site space live.1 small
    obtain ⟨_,dst,hb⟩ := site space live.2 small
    exact .next (Visit.descriptors src dst ha hb load store) (ih (by omega))

theorem linked (code : C.Copying.Checked header) (initial : Mirror b m flat)
    (ready : Holds j m) (apart : Apart j) :
    ∃ result updated, j.copy m = some result ∧
      (C.Copying.read header).map (·.bytes (2^64-1) j.count.toNat (j.input.address b).toNat (j.output.address b).toNat flat) =
        some updated ∧ Mirror b result.heap updated := by
  obtain ⟨state,copy,tr⟩ := ready.copy
  have runs := walk initial.toPlacement ready tr (by simp)
  have fits : (regions b j).n ≤ 2^64-1 := by change j.count.toNat ≤ _; have := j.count.toNat_lt; omega
  obtain ⟨f,cs,eq⟩ := runs.disjoint initial code fits (disjoint initial.toPlacement ready apart)
  exact ⟨state,f,copy,cs,eq⟩

end ViveProofs.Renderer.Views.ByteCopy
