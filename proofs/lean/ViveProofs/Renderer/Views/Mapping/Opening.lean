-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Replay

/-! The actual C guard either selects the scalar fallback or
    establishes the element count, capacity, initial cursors and
    optional upper bound on the captured word. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping
variable {find : Program.Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job}
variable (c : Check find w p) (a : Inputs w s p j)

include c a in
theorem upper : p.guard_.admits w.vars s = some (bounded p j.cap) := by
  have chosen := c.vars.2.2.2.2.1
  have read := a.captured
  cases key : p.guard_.bound with
  | none => simp [Range.admits,bounded,key]
  | some v =>
    obtain ⟨name,b⟩ := v
    cases cap : p.binding.captured with
    | none => simp [key,cap] at chosen
    | some pair =>
      obtain ⟨tmp,var⟩ := pair
      have eq : var = name := by simpa [key,cap] using chosen
      subst var
      simp only [Binding.value,cap] at read
      obtain ⟨value,ok,eq⟩ := Option.map_eq_some'.mp read
      simp [Range.admits,bounded,key,ok,←eq]

inductive Opens (w : Worker) (s : Slots) (p : Plan) (j : Job) : Option (Option Job) → Prop where
  | fallback : Opens w s p j (some none)
  | fast (bounds : j.fits p) (start : Closed w s) (limit : bounded p j.cap) : Opens w s p j (some (some j))

private theorem capacity {g : Range} (positive : 0 < g.ow) (whole : n % g.iw = 0) :
    g.short n len ↔ len / g.ow < n / g.iw := by
  by_cases same : g.iw = g.ow
  · rw [same] at whole
    have full := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero whole)
    simp [Range.short,same,Nat.div_lt_iff_lt_mul positive,full]
  · simp [Range.short,same]

include c a in
theorem open_ (rd : readWord s (w.params.length+1) = some r) (wr : readWord s (w.params.length+2) = some t) :
    Opens w s p j (p.open? w.vars s) := by
  obtain ⟨_,_,key,out,size,read,written,_⟩ := c.places
  simp only [Plan.open?,readName,getView,key,out,size,read,written,rd,wr,a.source,a.target,a.count,
    Option.bind_eq_bind,Option.some_bind,Option.pure_def,upper c a,a.captured]
  by_cases min : j.count.toNat / p.guard_.iw < p.guard_.minimum
  · rw [if_pos min]; exact .fallback
  rw [if_neg min]
  by_cases x : r ≠ 0
  · rw [if_pos x]; exact .fallback
  rw [if_neg x]
  by_cases y : t ≠ 0
  · rw [if_pos y]; exact .fallback
  rw [if_neg y]
  by_cases n : j.count ≠ j.input.len
  · rw [if_pos n]; exact .fallback
  rw [if_neg n]
  by_cases whole : j.count.toNat % p.guard_.iw ≠ 0
  · rw [if_pos whole]; exact .fallback
  rw [if_neg whole]
  have positive : 0 < p.guard_.ow := c.vars.2.2.1 ▸ (ByteIO.width p.target).1
  simp only [capacity (n := j.count.toNat) positive (by simpa using whole)]
  by_cases fit : j.output.len.toNat / p.guard_.ow < j.count.toNat / p.guard_.iw
  · rw [if_pos fit]; exact .fallback
  rw [if_neg fit]
  cases granted : bounded p j.cap
  · exact .fallback
  · simp at x y n whole
    rw [x] at rd
    rw [y] at wr
    exact .fast ⟨Nat.le_of_not_gt min,n,whole,Nat.le_of_not_gt fit⟩ (ByteCopy.initial rd wr) granted

end ViveProofs.Renderer.Views.Mapping
