-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.State
import ViveProofs.Renderer.Views.Mapping.Store
import ViveProofs.Renderer.Words.Narrow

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

omit c a in
private theorem small {lim : Limit} (checked : lim.small) (ok : fits lim.bound x) : Core.WordNarrow.Fits x := by
  cases h : lim.bound with
  | none => simp [Limit.small,h] at checked
  | some n =>
    have size : n.toNat < 2^32 := by simpa [Limit.small,h] using checked
    have below : x ≤ n := by simpa [fits,h] using ok
    exact Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp below) size

private theorem shrink (ok : fits c.route.limit.bound x) (seen : t.sample = atom x)
    (count : k < 64) (row : outputShift w c.route l k) :
    Steps find w s ks 1 (c.route.label l) t m (c.route.label (l+1)) {t with element := atom (x >>> k.toUInt64)} m := by
  have val := sampled c a t seen
  have put := ByteCopy.writeElement c.places.element a.room t (x >>> k.toUInt64)
  rcases row with full|⟨fit,narrow⟩
  · exact assign full (integer (shifted_word val count false)) put
  · obtain ⟨_,v⟩ := Words.Narrow.literal ⟨_,val⟩ (small fit ok) k.toUInt64
    simp only [Core.IR.Bin.eval,smallShift count] at v
    apply assign narrow _ put
    rw [C.Views.value,v]
    change some ((C.Scalar.CType.u64.convert ((x >>> k.toUInt64).toNat : Int)).toNat.toUInt64) = _
    rw [Workers.word_cast]
    exact congrArg some UInt64.ofNat_toNat

omit a in
def Retained (c : Check find w p) (t : Locals) (x : UInt64) :=
  c.method.first = false → p.source.bytes = 1 → t.element = atom x

theorem oneWrite (reusable : k=0 → Retained c t x) (ok : fits c.route.limit.bound x) (hit : k < p.target.bytes) (wb : j.output.store? m t.written (lane p.target x k) = some h)
    (seen : t.sample = atom x) :
    Steps find w s ks 4 (c.route.label (c.route.writeLane p k)) t m (c.route.label (c.route.writeLane p (k+1)))
      {t with element := atom (lane p.target x k).toUInt64,written := t.written+1} h := by
  obtain ⟨pick,store_,bump⟩ := c.steps.2 _ (List.mem_range.mpr hit)
  let middle := x >>> (p.target.shiftAt k).toUInt64
  let y := {t with element := atom middle}
  let z := {t with element := atom (lane p.target x k).toUInt64}
  let l := c.route.writeLane p k
  have part : Steps find w s ks 2 (c.route.label l) t m (c.route.label (l+2)) z m := by
    rcases pick with ⟨shift_,low_⟩|⟨pointer,idx,dist,width,shift_,low_⟩
    · have set_ := ByteCopy.writeElement c.places.element a.room y (lane p.target x k).toUInt64
      exact (shrink c a t ok seen (ByteIO.valid_shift _ hit) shift_).then_ (assign low_ (masked c a y seen rfl) set_)
    · have value := reusable idx pointer width
      have old := ByteCopy.loaded c.places a.toInputs t value
      have same : putWord w.vars (board w s t) c.route.temp x = some (board w s t) := by
        simpa [board,←value] using ByteCopy.writeElement c.places.element a.room t x
      have set_ := ByteCopy.writeElement c.places.element a.room t (lane p.target x k).toUInt64
      have changed := octet old
      have eq : lane p.target x k = x.toUInt8 := by simp [lane,dist]
      rw [←eq] at changed
      exact (assign shift_ (integer old) same).then_ (assign low_ changed set_)
  exact part.then_ <| (storeLane c a z store_ wb rfl).then_ (advanceWritten c a z bump)

end ViveProofs.Renderer.Views.Mapping
