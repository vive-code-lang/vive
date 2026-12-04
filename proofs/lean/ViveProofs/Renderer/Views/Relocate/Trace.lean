-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Relocate.State
import Vive.C.Views.Worker.Passage

/-! An uninterrupted sequence of plain C rows runs in the single
    worker interpreter and forms a closed passage under any
    enclosing resolver and caller stack. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

open C.Views.Program (Resolver Next Passage)

def simple (b : Block) := b matches .assign .. | .byte .. | .branch .. | .jump ..

inductive Sequence (w : C.Views.Worker) : Nat → C.Views.Frame → C.Views.Frame → Prop where
  | stop : Sequence w 0 f f
  | next (site : w.fetch f.label = some b) (plain : simple b)
      (ran : b.eval w.vars f.slots f.heap = some (.running after_)) (tail : Sequence w n after_ done) :
      Sequence w (n+1) f done

variable {w : C.Views.Worker} {n k : Nat} {f after_ limit : C.Views.Frame}

theorem Sequence.then_ (first : Sequence w n f after_) (next : Sequence w k after_ limit) :
    Sequence w (k+n) f limit := by
  induction first with
  | stop => exact next
  | next site plain ran tail ih => exact .next site plain ran (ih next)

private theorem next_ (site : w.fetch f.label = some b) (ran : b.eval w.vars f.slots f.heap = some (.running after_)) :
    C.Views.step w f = .running after_ := by simp [C.Views.step,site,ran]

theorem Sequence.run (seq : Sequence w n f after_) : C.Views.run w n f = .running after_ := by
  induction seq with
  | stop => rfl
  | next site plain ran tail ih => simpa only [C.Views.run,next_ site ran] using ih

private theorem advance (site : w.fetch f.label = some b) (plain : simple b)
    (ran : b.eval w.vars f.slots f.heap = some (.running after_)) :
    C.Views.Program.advance find w f ks = .go w after_ ks := by
  have step_ := next_ site ran
  cases b <;> first | contradiction | simp [C.Views.Program.advance,C.Views.Program.ordinary,site,step_]

theorem Sequence.passage (seq : Sequence w n f after_) :
    Passage find C.Views.Packed.portable n (.go w f ks) (.go w after_ ks) := by
  induction seq with
  | stop => exact .done
  | next site plain ran tail ih =>
    apply Passage.step
    · intro call_ seen
      cases Option.some.inj (site.symm.trans seen)
      contradiction
    · rw [advance site plain ran]; exact ih

variable {p : Plan} (c : Check w p) (s : C.Views.Slots)

def point (phase : Phase) (t : Cells) (m : Heap) : C.Views.Frame := ⟨c.route.label p phase,board c s t,m⟩

abbrev Steps (n : Nat) (x : Phase) (a : Cells) (m : Heap) (y : Phase) (t : Cells) (out : Heap) :=
  Sequence w n (point c s x a m) (point c s y t out)

theorem movement (ran : (c.route.block p x).eval w.vars (board c s a) m = some (.running (point c s y t out))) :
    Steps c s 1 x a m y t out := by
  have good : simple (c.route.block p x) := by cases x <;> rfl
  exact .next (c.row x) good ran .stop

end ViveProofs.Renderer.Views.Relocate
