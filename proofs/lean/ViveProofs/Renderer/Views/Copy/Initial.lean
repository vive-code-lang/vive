-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import ViveProofs.Renderer.Views.Copy.Slots

/-! Input preservation across private loop updates. -/
namespace ViveProofs.Renderer.Views.ByteCopy
open Vive C.Views C.Views.Copy
open Counted (operand)
open Workers (WordVal)
variable {w : Worker} {p : C.Views.Mapping.Range} {s : Slots} {j : Job}
variable {r : C.Views.Mapping.Route} (c : C.Views.Mapping.Layout w r p)

structure Inputs (w : Worker) (s : Slots) (j : Job) (dst : Nat) : Prop where
  source : readView s 0 = some j.input
  target : readView s dst = some j.output
  count : readWord s w.params.length = some j.count
  room : w.params.length+3 < s.size

def board (w : Worker) (s : Slots) := cells w.params.length s

variable (a : Inputs w s j p.dst) (t : Locals)
include c a

theorem input : getView w.vars (board w s t) (.name p.source) = some j.input := by
  have hold := before (s:=s) (t:=t) (Nat.zero_lt_succ w.params.length)
  simpa only [getView,c.input,Option.some_bind,readView,board,hold] using a.source

theorem output : getView w.vars (board w s t) (.name p.target) true = some j.output := by
  have hold := before (s:=s) (t:=t) (by have := c.args; omega : p.dst < w.params.length+1)
  simpa only [getView,c.output,Option.some_bind,readView,board,hold] using a.target

def access (w : Worker) (s : Slots) (t : Locals) := lookup w.vars (board w s t)

theorem limit : WordVal (access w s t) (operand (.name p.size)) j.count := by
  have hold := before (s:=s) (t:=t) (by omega : w.params.length < w.params.length+1)
  apply Renderer.Views.cell c.size
  simpa only [readWord,board,hold] using a.count

theorem reading : WordVal (access w s t) (operand (.name p.read)) t.read :=
  Renderer.Views.cell c.read (rd a.room t)

theorem writing : WordVal (access w s t) (operand (.name p.written)) t.written :=
  Renderer.Views.cell c.written (wr a.room t)

end ViveProofs.Renderer.Views.ByteCopy
