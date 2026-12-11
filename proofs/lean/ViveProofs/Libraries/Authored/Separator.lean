-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.Separator

/-! A full split session consists of selected calls on
    the original iterator, scan and pending probe. A limited
    session consumes its whole remainder at the last piece.
    The uncapped split is independent of the choice of ends. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Splitting
open Reference.Library.Collection.Separator
variable (lib : Inventory files) (t : Ty) (cap : Bool)
def marker (limit : Bool) := Ty.named (if limit then "SplitAtMost" else "SplitBothEnds") []
def openName (rev cap : Bool) := (if rev then "slice_rsplit" else "slice_split") ++ if cap then "n" else ""
def startName (other : Bool) := if other then "slice_split_next_back" else "slice_split_next"
def params (t : Ty) (cap other : Bool) := if other then [t] else [t,marker cap]
abbrev Method (n : String) (r : Rule) := Worker lib n [t,marker cap] r
structure Family where
  open_ : (rev : Bool) → Worker lib (openName rev cap) [t] (Catalog.Separator.start rev cap)
  start : (d : Bool) → Worker lib (startName d) (params t cap d) (Catalog.Separator.next d)
  probe : Method lib t cap "slice_split_probe" Catalog.Separator.probe
  answer : Method lib t cap "slice_split_answer" Catalog.Separator.reply
  finish : Method lib t cap "slice_split_finish" Catalog.Separator.finish
def certify : Result (Family lib t cap) := do
  let read := Worker.read lib
  return ⟨←Worker.both fun d=>read (openName d cap) [t] (Catalog.Separator.start d cap),
    ←Worker.both fun d=>read (startName d) (params t cap d) (Catalog.Separator.next d),
    ← read _ _ _,← read _ _ _,← read _ _ _⟩
variable {lib t cap}
inductive Walk (g : Family lib t cap) (f : Predicate) : Scan→Scan→Prop
  | end_ (s : Scan) (v : s.stopped) (probe : g.probe.runs s.ask) (finish : g.finish.runs s.finish) : Walk g f s s
  | step (s : Scan) (live : s.live) (probe : g.probe.runs s.ask) (reply : g.answer.runs (s.reply f live).spec)
      (walk : Walk g f (s.step f live) stop) : Walk g f s stop
theorem walk (g : Family lib t cap) (f : Predicate) (s : Scan) : Walk g f s (s.run f) := by
  rw [Scan.run];split
  · rename_i h;exact .step s h (g.probe.executes _) (g.answer.executes _) (walk g f _)
  · rename_i h;exact .end_ s (Decidable.byContradiction h) (g.probe.executes _) (g.finish.executes _)
termination_by s.measure
decreasing_by apply Scan.smaller
def direction (cap : Bool) (d : Direction) : Direction := if cap then fun _=>false else d
inductive Packet (g : Family lib t cap) (f : Predicate) (choose : Direction) : Bounds→List Interval→Prop
  | done (b : Bounds) (stop : ¬b.active) (begin_ : (g.start (choose b)).runs (enter (choose b) b)) : Packet g f choose b []
  | next (b : Bounds) (ok : b.active) (begin_ : (g.start (choose b)).runs (enter (choose b) b))
      (path : Walk g f (Scan.start b (choose b) ok) s)
      (last : b.last → s.piece=b.toWindow ∧ s.out=b.stop)
      (clear : ¬b.last → clean (mark f b.source) s.piece.low s.piece.high)
      (rest : Packet g f choose s.out xs) : Packet g f choose b (collect s.back (endpoints s.piece) xs)
theorem all (g : Family lib t cap) (f : Predicate) (d : Direction) (b : Bounds) :
    Packet g f d b (pieces b f d) := by
  rw [pieces];split
  · rename_i h
    let s := turn b f (d b) h
    have issued_ : s.bounds=b := issued
    refine .next b h ((g.start _).executes _) (walk g f _) ?_ ?_ (all g f d s.out)
    · intro l
      have eq := capped s (f:=f) tested (by rw [issued_];exact l)
      rw [issued_] at eq
      exact eq
    · intro v
      have eq := s.clear (f:=f) stops tested (by rw [issued_];exact v)
      rw [issued_] at eq
      exact eq
  · rename_i h;exact .done _ h ((g.start _).executes _)
termination_by b.height
decreasing_by exact short
def result (x : Start) (rev cap : Bool) (f : Predicate) (d : Direction) :=
  pieces (x.bounds rev cap) f (direction cap d)
theorem Family.session (g : Family lib t cap) (x : Start) (rev : Bool) (f : Predicate) (d : Direction) :
    let xs := result x rev cap f d
    (g.open_ rev).runs (begin_ rev cap x) ∧ Packet g f (direction cap d) (x.bounds rev cap) xs ∧
    (if cap then xs.length≤x.limit.toNat else Parts (mark f x.src) 0 x.src.data.size xs) := by
  refine ⟨(g.open_ _).executes _,all g f _ _,?_⟩
  cases cap
  · exact complete f d (x.bounds rev false) rfl Nat.zero_lt_one
  · exact atMost f _ (x.bounds rev true) rfl
end Splitting

end ViveProofs.Libraries.Authored
