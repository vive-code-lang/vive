-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Snapshot.Visit
import ViveProofs.Diagnostics.Captured.Scope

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

theorem selected (ok : Returned (Snapshot.resolve s choices path site) u (out,key) v) : Selected choices path key := by
  obtain ⟨actual,t,read,ok⟩ := then_.mp ok
  refine ⟨_,_,_,read_success read,?_⟩
  simp only [proceed] at ok
  split at ok <;> exact (Prod.mk.inj (given.mp ok).1).2.symm

def Roots (choices : Implementations) (dir : FilePath) (paths : List FilePath) (texts : Texts) :=
  ∀ req ∈ paths, ∃ path, Selected choices (dir / req) path ∧ has texts path.toString

private def source (tab : Table) (choices : Implementations) (providers : List FilePath) (dir path : FilePath) (s : Snapshot) :
    IO (ForInStep Snapshot) := do
  let (next,key) ← s.resolve choices (dir / path) none
  return .yield (← Snapshot.visit key next tab choices {providers})

private theorem walk {paths : List FilePath} (ok : Returned (forIn paths s (source tab choices providers dir)) u out v)
    (first : Recorded tab s) :
    Recorded tab out ∧ Extends s out ∧ Roots choices dir paths out.sourceTexts := by
  induction paths generalizing u s with
  | nil => cases (given.mp ok).1; exact ⟨first,.refl _,by simp [Roots]⟩
  | cons path paths ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨ack,b,read,ok⟩ := then_.mp ok
    obtain ⟨⟨next,key⟩,_,pick,read⟩ := then_.mp read
    dsimp only at read
    obtain ⟨after_,_,visited,pure_⟩ := then_.mp read
    cases (given.mp pure_).1
    have h := resolved pick
    have moved := visit visited (first.copy h.1)
    obtain ⟨valid,keep,roots⟩ := ih ok moved.valid
    have origin := h.2.trans (moved.extends_.trans keep)
    exact ⟨valid,origin,List.forall_mem_cons.mpr ⟨⟨_,selected pick,keep.keep moved.present⟩,roots⟩⟩

structure Loaded (tab : Table) (choices : Implementations) (dir : FilePath) (paths : List FilePath) (texts : Texts) : Prop where
  received : Received tab texts
  unique : (texts.map Prod.fst).Nodup
  requested : Roots choices dir paths texts

theorem Loaded.consistent (h : Loaded tab choices dir paths texts) : consistent tab texts := h.received.consistent

private theorem publish (recorded : Recorded tab s) (every : Roots choices dir paths s.sourceTexts) :
    Loaded tab choices dir paths s.sourceTexts.reverse := by
  refine ⟨by simpa [Received] using recorded.received,?_,?_⟩
  · rw [List.map_reverse]
    exact (List.reverse_perm _).nodup_iff.mpr recorded.distinct
  · simpa [Roots,has] using every

def lookup (supplied : Texts) := Std.HashMap.ofList supplied.reverse

theorem Recorded.published (h : Recorded tab s) : s.texts.reverse = rendered s.sourceTexts.reverse := by
  simp [h.lexical,rendered,List.map_reverse]

/-- Every requested root is present with the selected canonical or
    implementation path. A supplied text takes precedence wherever
    its physical path enters the recursive Core import traversal. -/
theorem capture_all (ok : Returned (captureRoots paths supplied_ choices modules owners interfaces) u out v) :
    ∃ dir start, Returned IO.currentDir u dir start ∧ Loaded (lookup supplied_) choices dir paths out.sourceTexts ∧
      out.texts = rendered out.sourceTexts ∧ out.preparedFrames = ∅ := by
  obtain ⟨snapshot,_,captured,ret⟩ := then_.mp ok
  cases (given.mp ret).1
  obtain ⟨dir,_,read,ok⟩ := then_.mp captured
  obtain ⟨s,_,scan,ok⟩ := then_.mp ok
  cases (given.mp ok).1
  obtain ⟨valid,extension,all⟩ := walk scan (Recorded.empty rfl rfl rfl)
  exact ⟨_,_,read,publish valid all,valid.published,extension.prepared⟩

theorem capture (ok : Returned (captureRoots paths supplied_ choices) u out v) :
    ∃ dir start, Returned IO.currentDir u dir start ∧ Loaded (lookup supplied_) choices dir paths out.sourceTexts ∧
      out.texts = rendered out.sourceTexts := by
  obtain ⟨dir,start,located,loaded,view,_⟩ := capture_all ok
  exact ⟨dir,start,located,loaded,view⟩

private theorem boundEntry (ok : Files.bindEntry base false seed name types = .ok out) :
    out.sourceTexts = base.sourceTexts ∧ out.texts = base.texts := by
  exact ⟨Captured.bound_source ok,Captured.bound ok⟩

theorem loadRoots (ok : Returned (Vive.Source.loadRoots ps texts choices seed name types) u files v) :
    ∃ dir start, Returned IO.currentDir u dir start ∧ Loaded (lookup texts) choices dir ps files.sourceTexts ∧
      files.texts = rendered files.sourceTexts := by
  obtain ⟨base,_,roots,finish⟩ := then_.mp ok
  obtain ⟨dir,start,directory,inputs⟩ := capture roots
  obtain ⟨raw,view⟩ := boundEntry (lifted.mp finish).1
  rw [raw,view]
  exact ⟨dir,start,directory,inputs⟩

theorem loadEntry (ok : Returned (Vive.Source.loadEntry path texts providers) u files v) :
    ∃ dir start, Returned IO.currentDir u dir start ∧ Loaded (lookup texts) {} dir [path] files.sourceTexts ∧
      files.texts = rendered files.sourceTexts := by
  unfold Vive.Source.loadEntry at ok
  obtain ⟨_,_,captured,finish⟩ := then_.mp ok
  obtain ⟨dir,_,directory,run⟩ := then_.mp captured
  obtain ⟨s,_,scan,ret⟩ := then_.mp run
  cases (given.mp ret).1
  obtain ⟨valid,_,roots⟩ := walk scan (Recorded.empty rfl rfl rfl)
  obtain ⟨raw,view⟩ := boundEntry (lifted.mp finish).1
  rw [raw,view]
  exact ⟨_,_,directory,publish valid roots,valid.published⟩

end Capture

end ViveProofs.Diagnostics.Editor
