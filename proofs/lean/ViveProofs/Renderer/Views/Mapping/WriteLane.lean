-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.State
import ViveProofs.Renderer.Views.Mapping.Store

/-! The four output labels shift a sample, take its low byte,
    store it and advance the output cursor. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping C.Views.Program
open ByteCopy (Locals board)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable (c : Check find w p) (a : Inputs w s p j) (t : Locals)
variable {m h : Heap} {k : Nat} {x : UInt64}
include c a

private theorem storeLane (row : w.fetch l = some (C.Views.Mapping.store p c.route.temp next))
    {b : UInt8} (store_ : j.output.store? m t.written b = some h) (sample_ : t.element = atom b.toUInt64) :
    Steps find w s ks 1 l t m next t h := by
  have x := integer (ByteCopy.writing c.places a.toInputs t)
  have y := integer (ByteCopy.loaded c.places a.toInputs t sample_)
  have dst := ByteCopy.output c.places a.toInputs t
  unfold ByteCopy.access Plan.base at x
  unfold ByteCopy.access at y
  unfold Plan.base at dst
  apply ByteCopy.motion row rfl
  simp [C.Views.Mapping.store,Block.eval,C.Views.access,enabled,x,y,dst,store_]

private theorem masked (sample : t.sample = atom x) (temp : t.element = atom (x >>> k.toUInt64)) :
    C.Views.value (ByteCopy.access w s t) (shiftedMask c.route k) = some (x >>> k.toUInt64).toUInt8.toUInt64 := by
  unfold shiftedMask
  split
  · subst k; simpa using octet (sampled c a t sample)
  · exact octet (ByteCopy.loaded c.places a.toInputs t temp)

theorem oneWrite (hit : k < p.target.bytes) (wb : j.output.store? m t.written (lane p.target x k) = some h)
    (seen : t.sample = atom x) :
    Steps find w s ks 4 (c.route.label (c.route.writeLane p k)) t m (c.route.label (c.route.writeLane p (k+1)))
      {t with element := atom (lane p.target x k).toUInt64,written := t.written+1} h := by
  obtain ⟨shift_,low_,store_,bump⟩ := c.steps.2 _ (List.mem_range.mpr hit)
  let middle := x >>> (p.target.shiftAt k).toUInt64
  let y := {t with element := atom middle}
  let z := {t with element := atom (lane p.target x k).toUInt64}
  have value := integer (shifted_word (sampled c a t seen) (ByteIO.valid_shift _ hit) false)
  have up := ByteCopy.writeElement c.places.element a.room t middle
  have set_ := ByteCopy.writeElement c.places.element a.room y (lane p.target x k).toUInt64
  exact (assign shift_ value up).then_ <| (assign low_ (masked c a y seen rfl) set_).then_ <|
    (storeLane c a z store_ wb rfl).then_ (advanceWritten c a z bump)

end ViveProofs.Renderer.Views.Mapping
