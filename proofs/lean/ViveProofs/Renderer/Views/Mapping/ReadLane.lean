-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.State
import ViveProofs.Renderer.Views.Mapping.Packing

/-! One input lane takes four scalar transitions. The body loads an
    octet, shifts it into its designated positions, combines it with
    the prefix and increments the byte cursor. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping C.Views.Program
open ByteCopy (Locals board)
open Workers (WordVal)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable (c : Check find w p) (a : Inputs w s p j) (t : Locals)
variable {m : Heap} {f : Nat → UInt8} {k : Nat}
include c a

private theorem loadLane (row : w.fetch l = some (C.Views.Mapping.load p c.route.temp next))
    (rb : j.input.load? m t.read = some x) :
    Steps find w s ks 1 l t m next {t with element := atom x.toUInt64} m := by
  have r := integer (ByteCopy.reading c.places a.toInputs t)
  have src := ByteCopy.input c.places a.toInputs t
  unfold ByteCopy.access Plan.base at r
  unfold Plan.base at src
  have put : putWord w.vars (board w s t) c.route.temp x.toUInt64 =
      some (board w s {t with element := atom x.toUInt64}) := ByteCopy.writeElement c.places.element a.room t _
  apply ByteCopy.motion row rfl
  simp [Mapping.load,Block.eval,C.Views.access,enabled,r,src,rb,put]

private theorem merged (hit : k < p.source.bytes)
    (lhs : t.sample = atom (acc p.source f k)) (rhs : t.element = atom (shifted p.source f k)) :
    WordVal (ByteCopy.access w s t) (combine c.route k) (acc p.source f (k+1)) := by
  have previous := sampled c a t lhs
  have byte_ := ByteCopy.loaded c.places a.toInputs t rhs
  by_cases first : k=0
  · subst k
    simpa [combine,acc] using byte_
  · rw [combine,if_neg first,←extend hit]
    exact (eval_binary .xor previous byte_).trans (Words.xor _ _)

theorem oneRead (hit : k < p.source.bytes) (rb : j.input.load? m t.read = some (f k))
    (seen : t.sample = atom (acc p.source f k)) :
    Steps find w s ks 4 (c.route.label (readLane k)) t m (c.route.label (readLane (k+1)))
      {t with element := atom (shifted p.source f k),sample := atom (acc p.source f (k+1)),read := t.read+1} m := by
  obtain ⟨load_,shift_,merge,bump⟩ := c.steps.1 _ (List.mem_range.mpr hit)
  let x := {t with element := atom (f k).toUInt64}
  let y := {t with element := atom (shifted p.source f k)}
  let z := {y with sample := atom (acc p.source f (k+1))}
  let a₁ := ByteCopy.loaded c.places a.toInputs x (b:=(f k).toUInt64) rfl
  have a₂ := integer (shifted_word a₁ (ByteIO.valid_shift _ hit) true)
  have up := ByteCopy.writeElement c.places.element a.room x (shifted p.source f k)
  have set_ := ByteCopy.writeSample c.places.sample a.room y (acc p.source f (k+1))
  have merge_ : Steps find w s ks 1 (c.route.label (readLane k+2)) y m (c.route.label (readLane k+3)) z m := by
    rcases merge with full|⟨fit,narrow⟩
    · exact assign full (integer (merged c a y hit seen rfl)) set_
    · have l := sampled c a y (b := acc p.source f k) seen
      have r := ByteCopy.loaded c.places a.toInputs y (b := shifted p.source f k) rfl
      have v := Words.LowBits.modular (op := .xor) (Words.LowBits.cast l) (Words.LowBits.cast r) rfl
      change Words.LowBits.Reads _ (combine32 c.route) (acc p.source f k ^^^ shifted p.source f k) at v
      rw [extend hit] at v
      exact assign narrow (wordValue (Words.LowBits.full v (prefix32 fit))) set_
  exact (loadLane c a t load_ rb).then_ <| (assign shift_ a₂ up).then_ <|
    merge_.then_ (advanceRead c a z bump)

end ViveProofs.Renderer.Views.Mapping
