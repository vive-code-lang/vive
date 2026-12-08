-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Operands

/-! A writable byte belongs to a mutable operand in the current C
    frame. Advancing a frame preserves the backing and may narrow
    the writable set. This composes across steps and nested windows. -/
namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference Interleaving
open C.Views (Vars Descriptor Location view? readView)

def contains (d : Descriptor) (r : ByteRegion) (i : Nat) :=
  ∃ p, d.data = some p ∧ .stored p.region = r ∧ p.offset ≤ i ∧ i < p.offset + d.len.toNat

def footprint (vars : Vars) (slots : C.Views.Slots) (r : ByteRegion) (i : Nat) :=
  ∃ (k : Nat) (d : Descriptor), (vars[k]?).map (·.mode.kind) = some (.bytes true) ∧
    slots[k]? = some (some (.view d)) ∧ contains d r i

variable {vars : Vars} {c : C.Views.Slots} {m : Memory} {d : Descriptor}

theorem encoded (enc : Encodes d v) (within : covers v r i) : contains d r i := by
  rcases enc.location with ptr | ⟨_,nil⟩
  · exact ⟨_,ptr,(ByteRegion.stored_get _ _).trans within.1,within.2.1,by simpa [enc.length] using within.2.2⟩
  · unfold covers at within
    omega

private theorem permitted (ok : view? vars p true = some k) : (vars[k]?).map (·.mode.kind) = some (.bytes true) := by
  have allowed := (Option.filter_eq_some.mp ok).2
  cases get : vars[k]? with
  | none => simp [get] at allowed
  | some v =>
    cases kind : v.mode.kind <;> simp [get,kind] at allowed ⊢
    exact allowed

theorem confined (place : view? vars p true = some k) (load : C.Views.getView vars c p true = some d)
    (enc : Encodes d v) (edit : Confined (covers v) m after) : Confined (footprint vars c) m after := by
  apply edit.weaken
  intro r i hit
  refine ⟨k,d,permitted place,?_,encoded enc hit⟩
  simp only [C.Views.getView,place,Option.some_bind,readView] at load
  split at load <;> cases load
  assumption

theorem inheritedFootprint (hit : footprint vars (C.Views.inherit c) r i) : footprint vars c r i := by
  obtain ⟨k,d,ty,got,inside⟩ := hit
  refine ⟨k,d,ty,?_,inside⟩
  simp only [C.Views.inherit,Array.getElem?_map] at got
  obtain ⟨cell,seen,same⟩ := Option.map_eq_some.mp got
  obtain ⟨x,element,eq⟩ := Option.map_eq_some.mp same
  cases x <;> cases eq
  exact seen.trans (congrArg some element)

theorem initialFootprint (h : c.size = params.length) (hit : footprint (params ++ locals)
    (c ++ Array.replicate locals.length none) r i) : footprint params c r i := by
  obtain ⟨k,d,kind,view,hits⟩ := hit
  by_cases inside : k < c.size
  · rw [List.getElem?_append_left (by rwa [←h])] at kind
    rw [Array.getElem?_append_left inside] at view
    exact ⟨k,d,kind,view,hits⟩
  · rw [Array.getElem?_append_right (by omega),Array.getElem?_replicate] at view
    split at view <;> cases view

structure Effects (vars : Vars) (c out : C.Views.Slots) (m after : Memory) : Prop where
  bytes : Confined (footprint vars c) m after
  permits : ∀ r i, footprint vars out r i → footprint vars c r i

theorem Effects.refl : Effects vars c c m m := ⟨.refl,fun _ _ h => h⟩

theorem Effects.trans (a : Effects vars c t m x) (b : Effects vars t u x y) : Effects vars c u m y :=
  ⟨a.bytes.trans (b.bytes.weaken a.permits),fun r i h => a.permits r i (b.permits r i h)⟩

theorem Effects.write (ok : Confined (footprint vars c) m after) : Effects vars c c m after := ⟨ok,fun _ _ h => h⟩

theorem Effects.scalar (k : Nat) (x : C.Views.Value) (nonview : ∀ d, x ≠ .view d) :
    Effects vars c (c.set! k (some x)) m m := by
  refine ⟨.refl,?_⟩
  rintro r i ⟨j,d,ty,pos,hit⟩
  refine ⟨j,d,ty,?_,hit⟩
  by_cases same : k = j
  · subst j
    have inside : k < c.size := by simpa using (Array.getElem?_eq_some_iff.mp pos).1
    simp [inside,nonview] at pos
  · simpa [same] using pos

theorem Effects.assign (k : Nat) (x : UInt64) : Effects vars c (c.set! k (some (.word x))) m m :=
  .scalar k _ (by simp)

theorem Effects.enter {params locals : Vars} (h : c.size = params.length)
    (edit : Effects (params ++ locals) (c ++ Array.replicate locals.length none) t m after) :
    Confined (footprint params c) m after := edit.bytes.weaken (fun _ _ => initialFootprint h)

end ViveProofs.Renderer.Views
