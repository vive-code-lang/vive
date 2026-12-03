-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Snapshot.Visit
import ViveProofs.Diagnostics.Editor.Snapshot.Binding

/-! Canonical resolution, selected implementations and exact supplied text for every physical import closure. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Capture
open Vive.Source
open Returned

open _root_.System (FilePath)

def choose (choices : Implementations) (path : FilePath) := (choices[path.toString]?).elim path FilePath.mk

def Selected (choices : Implementations) (path key : FilePath) :=
  ∃ u actual v, Returned (Vive.Surface.ModuleGraph.overlayPath path) u actual v ∧ key = choose choices actual

theorem read_success (ok : Returned (readAt path site action) u x v) : Returned action u x v := by
  unfold readAt Returned at ok
  change EStateM.tryCatch action _ u = .ok x v at ok
  unfold EStateM.tryCatch at ok
  cases r : action u <;> rw [r] at ok
  · exact r.trans ok
  · contradiction

theorem selected (ok : Returned (Snapshot.resolve s choices path site) u (out,key) v) : Selected choices path key := by
  obtain ⟨actual,t,read,ok⟩ := then_.mp ok
  refine ⟨_,_,_,read_success read,?_⟩
  simp only [proceed] at ok
  split at ok <;> exact (Prod.mk.inj (given.mp ok).1).2.symm

def Roots (choices : Implementations) (dir : FilePath) (paths : List FilePath) (texts : Texts) :=
  ∀ req ∈ paths, ∃ path, Selected choices (dir / req) path ∧ has texts path.toString

private def source (tab : Table) (choices : Implementations) (dir path : FilePath) (s : Snapshot) :
    IO (ForInStep Snapshot) := do
  let (next,key) ← s.resolve choices (dir / path) none
  return .yield (← Snapshot.visit key next tab choices)

private theorem walk {paths : List FilePath} (ok : Returned (forIn paths s (source tab choices dir)) u out v)
    (first : Recorded tab s) : Recorded tab out ∧ Extends s out ∧ Roots choices dir paths out.texts := by
  induction paths generalizing u s with
  | nil => cases (given.mp ok).1; exact ⟨first,.same rfl,by simp [Roots]⟩
  | cons path paths ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨ack,b,read,ok⟩ := then_.mp ok
    obtain ⟨⟨next,key⟩,_,pick,read⟩ := then_.mp read
    dsimp only at read
    obtain ⟨after_,_,visited,pure_⟩ := then_.mp read
    cases (given.mp pure_).1
    have h := resolved pick
    have moved := visit visited (first.copy h)
    obtain ⟨valid,keep,roots⟩ := ih ok moved.valid
    have origin := (Extends.same h.2).trans (moved.extends_.trans keep)
    refine ⟨valid,origin,?_⟩
    exact List.forall_mem_cons.mpr ⟨⟨_,selected pick,keep.keep moved.present⟩,roots⟩

structure Loaded (tab : Table) (choices : Implementations) (dir : FilePath) (paths : List FilePath) (texts : Texts) : Prop where
  consistent : consistent tab texts
  unique : (texts.map Prod.fst).Nodup
  requested : Roots choices dir paths texts

private theorem publish (recorded : Recorded tab s) (every : Roots choices dir paths s.texts) :
    Loaded tab choices dir paths s.texts.reverse := by
  refine ⟨by simpa [consistent] using recorded.text,?_,?_⟩
  · rw [List.map_reverse]
    exact (List.reverse_perm _).nodup_iff.mpr recorded.distinct
  · simpa [Roots,has] using every

def lookup (supplied : Texts) := Std.HashMap.ofList supplied.reverse

/-- Every requested root is present with the selected canonical or
    implementation path. A supplied text takes precedence wherever
    its physical path enters the recursive Core import traversal. -/
theorem capture (ok : Returned (captureRoots paths supplied_ choices frames) u out v) :
    ∃ dir start, Returned IO.currentDir u dir start ∧ Loaded (lookup supplied_) choices dir paths out.texts := by
  obtain ⟨dir,_,read,ok⟩ := then_.mp ok
  obtain ⟨s,_,scan,ok⟩ := then_.mp ok
  cases (given.mp ok).1
  obtain ⟨valid,_,all⟩ := walk scan (Recorded.empty rfl rfl)
  exact ⟨_,_,read,publish valid all⟩

theorem loadRoots (ok : Returned (Vive.Source.loadRoots ps texts choices frames seed name types) u files v) :
    ∃ dir start, Returned IO.currentDir u dir start ∧ Loaded (lookup texts) choices dir ps files.texts := by
  obtain ⟨base,_,roots,finish⟩ := then_.mp ok
  obtain ⟨dir,start,directory,inputs⟩ := capture roots
  rw [bound (lifted.mp finish).1]
  exact ⟨dir,start,directory,inputs⟩

end Capture

end ViveProofs.Diagnostics.Editor
