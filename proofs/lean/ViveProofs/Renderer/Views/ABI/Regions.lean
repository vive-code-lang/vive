-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.ABI.Inputs
import ViveProofs.Renderer.Views.ABI.Separation
import ViveProofs.Renderer.Views.Artifact

/-! During execution every modified byte belongs to a mutable public
    operand. The preflight separates its coordinates from the result
    objects and read-only operands. During publication the worker's
    final bytes in all views are retained. -/
namespace ViveProofs.Renderer.Views.ABI
open Vive.C.Views Public
open Vive.Core.Reference (Memory ByteRegion)
open Vive.Core.Reference.Interleaving (Confined)
variable {h : Caller} {w : Wrapper} {p : Location} {v : Region}
variable {r : ByteRegion} {i k : Nat} {m final : Memory} {a : Artifact req source root origin profile}

def writable (w : Wrapper) (h : Caller) (r : ByteRegion) (i : Nat) :=
  ∃ k, Region.view k true ∈ w.regions ∧ contains (h.view k) r i

theorem member (ty : (w.inputs[k]?).map Mode.kind = some (.bytes edit)) :
    Region.view k edit ∈ w.regions := by
  simp only [Wrapper.regions,regions,List.mem_append]
  left
  refine List.mem_filterMap.mpr ⟨(.bytes edit,k),List.mem_zipIdx_iff_getElem?.mpr ?_,rfl⟩
  simpa using ty

theorem writes_of {params : Vars} (matches_ : params.map Variable.mode = w.modes) (ok : Operands w h m)
    (hit : footprint params (h.actuals w.outputs.length) r i) :
    writable w h r i := by
  obtain ⟨k,d,ty,pos,covered⟩ := hit
  have modes : (w.modes[k]?).map Mode.kind = some (.bytes true) := by
    rw [←matches_]
    simpa [Function.comp_def] using ty
  have inside : k < h.inputs.length := by
    by_cases bad : k < h.inputs.length
    · exact bad
    simp [Caller.actuals,List.getElem?_append,bad,List.getElem?_replicate] at pos
  have get : h.inputs[k]? = some (.view d) := by
    simpa [Caller.actuals,List.getElem?_append,inside] using pos
  rw [ok.size] at inside
  rw [Wrapper.modes,List.getElem?_append_left inside] at modes
  exact ⟨k,member modes,by simpa [Caller.view,get] using covered⟩

theorem writes (ok : Operands a.header.wrapper h m)
    (hit : footprint a.image.definition.worker.params (h.actuals a.header.wrapper.outputs.length) r i) :
    writable a.header.wrapper h r i :=
  writes_of a.arguments ok hit

theorem respective (hit : contains (h.view k) p.region p.offset) :
    ∃ j, j < (Region.range h.addresses (.view k true)).size.toNat ∧ h.coord (.view k true) j = some p := by
  obtain ⟨base,ptr,id,lo,hi⟩ := hit
  refine ⟨p.offset-base.offset,?_,?_⟩
  · change _ < (h.view k).len.toNat
    omega
  · simp [Caller.coord,Caller.base,ptr,Location.plus,ByteRegion.stored.inj id,Nat.add_sub_of_le lo]

/-- Bytes outside mutable inputs retain their original values through
    worker execution, including every output-object byte on refusal. -/
theorem preserved (adm : Admitted h.addresses w.regions) (effects : Confined (writable w h) m final)
    (mem : v ∈ w.regions) (other : ∀ k, v ≠ .view k true) (inside : i < (v.range h.addresses).size.toNat)
    (ptr : h.coord v i = some p) : p.load? final.regions = p.load? m.regions := by
  apply kept effects
  rintro ⟨k,there,hit⟩
  obtain ⟨j,hj,place⟩ := respective hit
  exact other k (exclusive adm there mem rfl hj inside place ptr).1.symm

private theorem map_same {f g : α → Option β} (same : ∀ i ∈ xs, f i = g i) : List.mapM f xs = List.mapM g xs := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    rw [List.mapM_cons,List.mapM_cons,same i (.head _),ih (fun x hx => same x (.tail i hx))]

theorem read_preserved (adm : Admitted h.addresses w.regions) (effects : Confined (writable w h) m final)
    (mode : w.byValue = false) (bound : i < w.outputs.length) :
    h.read i final.regions = h.read i m.regions := by
  have eq : (List.range 8).mapM (fun j => (h.loc (i,j)).bind (·.load? final.regions)) =
      (List.range 8).mapM (fun j => (h.loc (i,j)).bind (·.load? m.regions)) := by
    apply map_same
    intro j inside
    cases ptr : h.loc (i,j) with
    | none => rfl
    | some loc =>
      exact preserved adm effects (resultIn mode bound) (by simp) (List.mem_range.mp inside) ptr
  simp only [Caller.read,eq]

/-- The stores that publish the result words cannot touch a byte
    belonging to any of the public views. -/
theorem Writes.keepsView (effect : Writes h values (positions w.outputs.length) heap out)
    (adm : Admitted h.addresses w.regions) (mode : w.byValue = false)
    (mem : Region.view k edit ∈ w.regions) (inside : i < (h.view k).len.toNat)
    (ptr : h.coord (.view k edit) i = some p) : p.load? out = p.load? heap := by
  apply effect.kept
  intro j pos same
  obtain ⟨within,lane⟩ := position_iff.mp pos
  have eq := (exclusive adm (resultIn mode within) mem rfl lane inside same ptr).1
  cases eq

end ViveProofs.Renderer.Views.ABI
