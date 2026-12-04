-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Check
import Vive.C.Views.Mapping.Result
import ViveProofs.Renderer.Views.Mapping.Expressions

/-! Keep the variable frame fixed outside the five private cells
    changed by the scalar element traversal. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping C.Views.Program
open Counted (operand)
open ByteCopy (Locals board)
abbrev atom := ByteCopy.atom
open Workers (WordVal)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable (c : Check find w p)

structure Inputs (w : Worker) (s : Slots) (p : Plan) (j : Job) extends ByteCopy.Inputs w s j.toJob where
  roomCap : p.binding.captured.isSome → w.params.length+8 < s.size
  captured : p.binding.value w.vars s = some j.cap

def point (w : Worker) (s : Slots) (ks : List Saved) (l : String) (t : Locals) (m : Heap) :=
  Next.go w ⟨l,board w s t,m⟩ ks

abbrev Steps (find : Resolver) (w : Worker) (s : Slots) (ks : List Saved) (n : Nat)
    (i : String) (t : Locals) (m : Heap) (o : String) (u : Locals) (h : Heap) :=
  Passage find C.Views.Packed.portable n (point w s ks i t m) (point w s ks o u h)

theorem assign (spec : w.fetch l = some (.assign dst e k)) (val : C.Views.value (ByteCopy.access w s t) e = some x)
    (put : putWord w.vars (board w s t) dst x = some (board w s v)) :
    Steps find w s ks 1 l t m k v m := by
  apply ByteCopy.motion spec rfl
  unfold ByteCopy.access at val
  simp [Block.eval,val,put]

theorem go (spec : w.fetch l = some (.jump k)) : Steps find w s ks 1 l t m k t m :=
  ByteCopy.motion spec rfl rfl

variable (a : Inputs w s p j) (t : Locals)
include c a

theorem sampled (seen : t.sample = atom b) : WordVal (ByteCopy.access w s t) (operand c.route.sample) b :=
  Renderer.Views.cell c.places.sample (ByteCopy.sample a.room t seen)

theorem decideNext : Steps find w s ks 1 p.fallback t m
    (if t.read.toNat < j.count.toNat then c.route.label 1 else p.exit) t m := by
  have v := condition ((asWord (ByteCopy.reading c.places a.toInputs t)).lt (asWord (ByteCopy.limit c.places a.toInputs t)))
  unfold ByteCopy.access Plan.base at v
  apply ByteCopy.motion c.start.1 rfl
  simp [Block.eval,v,UInt64.lt_iff_toNat_lt]

theorem clear : Steps find w s ks 1 (c.route.label 1) t m (c.route.label 2) {t with sample := atom 0} m :=
  assign c.start.2 (integer (literal 0)) (ByteCopy.writeSample c.places.sample a.room t 0)

theorem advanceRead (row : w.fetch at_ = some (.assign (.name p.guard_.read) (Counted.bump (.name p.guard_.read)) next)) :
    Steps find w s ks 1 at_ t m next {t with read := t.read+1} m :=
  assign row (integer (CountedLoop.increased (ByteCopy.reading c.places a.toInputs t))) (ByteCopy.writeRd c.places.read a.room t _)

theorem advanceWritten (row : w.fetch at_ = some (.assign (.name p.guard_.written) (Counted.bump (.name p.guard_.written)) next)) :
    Steps find w s ks 1 at_ t m next {t with written := t.written+1} m :=
  assign row (integer (CountedLoop.increased (ByteCopy.writing c.places a.toInputs t))) (ByteCopy.writeWr c.places.written a.room t _)

end ViveProofs.Renderer.Views.Mapping
