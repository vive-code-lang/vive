-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.Boundaries
import Vive.Core.Reference.Library.Collection.Boundary.History

/-! The actual grouped and inclusive slice workers return the
    unique sequence of maximal parts. Each turn can take from
    either end. The trace includes every probe and reply. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Boundaries
open Reference.Library.Collection.Boundary
open Catalog.Boundaries (name startName)
variable (lib : Inventory files) (t : Ty) (m : Mode)
abbrev Method (suffix : String) (r : Rule) := Worker lib (name m++suffix) [t] r
structure Family where
  init : Worker lib (name m) [t] Catalog.Boundaries.init
  measure : Method lib t m "_size_hint" Catalog.Boundaries.measure
  part : (back : Bool) → Worker lib (startName m back) [t] (Catalog.Boundaries.start_ m back)
  probe : Method lib t m "_probe" (Catalog.Boundaries.probe m)
  reply : Method lib t m "_answer" (Catalog.Boundaries.next m)
  publish : Method lib t m "_finish" (Catalog.Boundaries.publish m)
def certify : Result (Family lib t m) := do
  let read id r := Worker.read lib id [t] r
  return ⟨← read _ _,← read _ _,← Worker.both (fun _ => read _ _),← read _ _,← read _ _,← read _ _⟩

variable {lib t m} (a : Family lib t m)
namespace Family
theorem opened (s : Slice) : a.init.runs (open_ s) := a.init.executes s.all.initial
theorem measured {w : Window} (v : w.valid) : a.measure.runs (hint w) := by
  rw [←hints w v]; exact a.measure.executes _
theorem start_ {w : Window} (v : w.valid) (b : Bool) : (a.part b).runs (begin_ w m b) := by
  rw [←begin_exact w m b v]; exact (a.part b).executes _
theorem probing {w : Window} (v : w.valid) (ok : w.point m b p) : a.probe.runs (ask w m b p) := by
  rw [←ask_exact v ok]; exact a.probe.executes _
theorem answering {w : Window} (v : w.valid) (active : w.pending p) (x : UInt64) : a.reply.runs (respond w m b p x) := by
  have live : p.size<w.length := by simp [Window.pending] at active; exact active.2
  rw [←response_exact v live m]; exact a.reply.executes _
theorem publishing {w : Window} (v : w.valid) (ok : w.point m b p) : a.publish.runs (finish w b p) := by
  rw [←finish_exact v ok.2.1 m]; exact a.publish.executes _

structure Attempt (w : Window) (b : Bool) (p : Point) : Prop where
  probe : a.probe.runs (ask w m b p)
  finish : a.publish.runs (finish w b p)
inductive Scan (w : Window) (b : Bool) (f : Judge) : Point → Nat → Prop where
  | done : w.pending p=false → Attempt a w b p → Scan w b f p p.size
  | more : w.pending p → Attempt a w b p → a.reply.runs (respond w m b p (w.reply m b f p)) →
      Scan w b f (w.next m b f p) n → Scan w b f p n

theorem scan {w : Window} (v : w.valid) (ok : w.point m b p) (path : Walk w m b f p n) : Scan a w b f p n := by
  induction path with
  | done done => exact .done done ⟨a.probing v ok,a.publishing v ok⟩
  | more live _ ih =>
    exact .more live ⟨a.probing v ok,a.publishing v ok⟩ (a.answering v live _) (ih (Window.step ok live _))

structure Starts (w : Window) (b : Bool) : Prop where
  hint : a.measure.runs (hint w)
  started : (a.part b).runs (begin_ w m b)
inductive Emits (f : Judge) (d : Direction) : Window → List Endpoints → Prop where
  | empty : w.length=0 → Starts a w (d w) → Emits f d w []
  | turn : 0<w.length → Starts a w (d w) → Scan a w (d w) f (first m (d w)) n →
      Emits f d (w.tail (d w) n) xs → Emits f d w (place (d w) (w.piece (d w) n).ends xs)
theorem emits {w : Window} (h : History m f d w xs) (v : w.valid) : Emits a f d w xs := by
  induction h with
  | empty eq => exact .empty eq ⟨a.measured v,a.start_ v _⟩
  | turn live walk _ ih =>
    exact .turn live ⟨a.measured v,a.start_ v _⟩ (a.scan v (start _ live ..) walk)
      (ih (Window.tail_valid v (walk.nearest live).bound _))

/-- All choices of ends publish the same consecutive maximal segments in original order. -/
theorem partition (s : Slice) (f : Judge) :
    a.init.runs (open_ s) ∧ ∃ xs, s.all.segments m f xs ∧ ∀ direction, Emits a f direction s.all xs := by
  obtain ⟨xs,h⟩ := exists_history m f (fun _ => false) s.all s.all_valid
  refine ⟨a.opened s,xs,h.segments s.all_valid s.anchored,fun direction => ?_⟩
  obtain ⟨ys,g⟩ := exists_history m f direction s.all s.all_valid
  rw [h.independent g]
  exact a.emits g s.all_valid
end Family
end Boundaries

end ViveProofs.Libraries.Authored
