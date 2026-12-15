-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Seeking.Shape
import ViveProofs.Renderer.Views.Lanes.State

/-! The needle and bound keep their initial meanings across
    the search. Publishing a later byte replaces both intermediate
    scratch writes, leaving every other slot unchanged. -/
namespace ViveProofs.Renderer.Views.Seeking
open Vive C.Views C.Views.Seeking
variable {w : Worker} {p : Plan} {s t : Slots} {i end_ len key : UInt64} {a : Descriptor} {heap : Heap}
open Workers (WordVal)
open Lanes (limit from_limit fixed)

variable {k : Shape w p}

abbrev temp (k : Shape w p) := Lanes.temp k.toLayout
abbrev written (k : Shape w p) := Lanes.written k.toLayout

structure At (k : Shape w p) (s : Slots) (data : Descriptor) (pos bound needle : UInt64) : Prop
    extends Lanes.At k.toLayout s data pos bound where
  needle : limit w.vars s p.key = some needle

variable (h : At k s a i end_ key)
include h

theorem At.argument : WordVal (lookup w.vars s) p.key.expr key := from_limit h.needle

theorem At.possible (ok : p.query.permit key x = some true) : C.Views.Seeking.possible p x := by
  unfold C.Views.Seeking.possible
  cases q : p.query with
  | needle =>
    cases seek : p.key with
    | arg id => simp
    | fixed n =>
      have same : n = key := by simpa [limit,seek] using h.needle
      simpa [same,Query.permit,q] using ok
  | repeated => rfl
  | masked bits value => simpa [q,Query.permit] using ok
  | while_ e =>
    simp only [q,Query.permit] at ok
    simp [Query.permit,ok]

theorem At.keep (x) : At k (temp k s x) a i end_ key :=
  ⟨h.toAt.keep x,(fixed k.apart (.inr rfl)).trans h.needle⟩

theorem At.wrote (x j) : At k (written k s x j) a j end_ key :=
  ⟨h.toAt.wrote x j,(fixed k.apart (.inl rfl)).trans (h.keep x).needle⟩

end ViveProofs.Renderer.Views.Seeking
