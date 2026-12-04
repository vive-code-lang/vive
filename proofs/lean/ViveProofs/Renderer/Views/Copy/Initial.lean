-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import ViveProofs.Renderer.Views.Copy.Slots

/-! Input preservation across private loop updates. -/
namespace ViveProofs.Renderer.Views.ByteCopy
open Vive C.Views C.Views.Copy
open Counted (operand)
open Workers (WordVal)
variable {find : Program.Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job}
variable (c : Check find w p)

structure Inputs (w : Worker) (s : Slots) (j : Job) : Prop where
  source : readView s 0 = some j.input
  target : readView s 1 = some j.output
  count : readWord s w.params.length = some j.count
  room : w.params.length+6 < s.size

def board (w : Worker) (s : Slots) := cells w.params.length s

variable (a : Inputs w s j) (t : Locals)
include c a

theorem input : getView w.vars (board w s t) (.name p.source) = some j.input := by
  have hold := before (s:=s) (t:=t) (Nat.zero_lt_succ (w.params.length+2))
  simpa only [getView,c.layout.input,Option.some_bind,readView,board,hold] using a.source

theorem output : getView w.vars (board w s t) (.name p.target) true = some j.output := by
  have hold := before (s:=s) (t:=t) (by omega : 1 < w.params.length+3)
  simpa only [getView,c.layout.output,Option.some_bind,readView,board,hold] using a.target

def access (w : Worker) (s : Slots) (t : Locals) := lookup w.vars (board w s t)

theorem limit : WordVal (access w s t) (operand (.name p.size)) j.count := by
  have hold := before (s:=s) (t:=t) (by omega : w.params.length < w.params.length+3)
  apply Renderer.Views.cell c.layout.size
  simpa only [readWord,board,hold] using a.count

theorem reading : WordVal (access w s t) (operand (.name p.read)) t.read :=
  Renderer.Views.cell c.layout.read (rd a.room t)

theorem writing : WordVal (access w s t) (operand (.name p.written)) t.written :=
  Renderer.Views.cell c.layout.written (wr a.room t)

theorem loaded (seen : t.element = atom b) : WordVal (access w s t) (operand c.route.scratch.element) b :=
  Renderer.Views.cell c.layout.element (element a.room t seen)

end ViveProofs.Renderer.Views.ByteCopy
