-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Region.Walk
import ViveProofs.Arithmetic.Ambient.Region.Provider
import Vive.Core.Reference.SlotTransfer

/-!
# Passing the reduction operands to the numerical provider

The selected registers give the accumulator and all sample
values in order, followed by the single vacant destination.
The live prefix of the callee's frame is exactly the sequence
of words boxed at its declared floating precision.
-/

namespace ViveProofs.Arithmetic.Ambient.Region

open Vive Core Reference
open Vive.Core.Reference.Ambient.Region
open Vive.Core.Reference.Ambient.Formula (packed frame resultSlots)
open Vive.IEEE.Ambient (bits wordBits)
variable {d : Plan} {pt : Point d} {s : Slots}

abbrev sources (d : Plan) := d.accumulator :: (d.lanes.map Lane.value ++ d.captured)

private theorem slots (p : IEEE.Precision) (xs : List UInt64) :
    packed (xs.map fun _ => .fp p) xs = xs.map (fun n => some (.fp p (bits p n))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change some _ :: packed _ _ = _ :: _
    rw [ih]
    rfl

theorem get {α : Type} [Inhabited α] {xs : Array α} {i : Nat} {value : α} (hit : xs[i]? = some value) : xs[i]! = value := by
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp hit
  rw [getElem!_pos xs i bound,eq]

private theorem pending (h : Holds pt s d.request) (r : Lane) (used : r ∈ d.lanes) :
    s[r.value]! = some (.fp d.p (bits d.p (r.word pt.x pt.i.toNat))) := by
  have mem : (r.value,Atom.sample r) ∈ d.pending := List.mem_append_left _ (List.mem_map.mpr ⟨r,used,rfl⟩)
  exact get (h (r.value,.sample r) (by simp [Plan.request,Plan.kept,mem]))

theorem requests (h : Holds pt s d.request) :
    packed d.operation.inputs (wires pt) = (sources d).map (fun i => s[i]!) := by
  rw [input_ports pt,slots]
  have sum_ := get (h (d.accumulator,.sum) (.head _))
  simp only [wires,sources,List.map_cons,sum_,Atom.eval,bits_word,List.cons.injEq,true_and]
  have capture i (hi : i ∈ d.captured) : s[i]! = some (.fp d.p (bits d.p (pt.x.words i))) := by
    have use_ : (i,Atom.scalar i) ∈ d.pending := List.mem_append_right _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
    exact get (h (i,.scalar i) (by simp [Plan.request,Plan.kept,use_]))
  simp only [Plan.samples,List.map_append,List.map_map,Function.comp_def,bits_word]
  have left := List.map_congr_left (fun r hr => (pending h r hr).symm)
  have right := List.map_congr_left (fun i hi => (capture i hi).symm)
  rw [left,right]

theorem sent (h : Holds pt s d.request) : SlotTransfer.actuals s d.ids = frame d.operation (wires pt) none := by
  have blank : s[d.next]! = none := get (h (d.next,.vacant) (.tail _ (.head _)))
  rw [frame,requests h]
  simp only [SlotTransfer.actuals,Plan.ids,List.map_append,List.map_cons,List.map_nil,blank]
  rfl

theorem received (h : Holds pt s d.request) (v : IEEE.Raw d.p) :
    frame d.operation (wires pt) (some [wordBits v]) = ((sources d).map (s[·]!) ++ [some (Value.fp d.p v)]).toArray := by
  rw [frame,requests h]
  change ((sources d).map (s[·]!) ++ [some (Value.fp d.p (bits d.p (wordBits v)))]).toArray = _
  rw [bits_word]

end ViveProofs.Arithmetic.Ambient.Region
