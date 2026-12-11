-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Snapshot.Visit
import ViveProofs.Diagnostics.Captured.Binding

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

private def source (tab : Table) (choices : Implementations) (dir path : FilePath) (s : Snapshot) :
    IO (ForInStep Snapshot) := do
  let (next,key) ← s.resolve choices (dir / path) none
  return .yield (← Snapshot.visit key next tab choices)

private theorem walk {paths : List FilePath} (ok : Returned (forIn paths s (source tab choices dir)) u out v)
    (first : Recorded tab s) :
    Recorded tab out ∧ Extends s out ∧ Roots choices dir paths out.texts ∧ Entry s out.entryValues? := by
  induction paths generalizing u s with
  | nil => cases (given.mp ok).1; exact ⟨first,.refl _,by simp [Roots],.inl rfl⟩
  | cons path paths ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨ack,b,read,ok⟩ := then_.mp ok
    obtain ⟨⟨next,key⟩,_,pick,read⟩ := then_.mp read
    dsimp only at read
    obtain ⟨after_,_,visited,pure_⟩ := then_.mp read
    cases (given.mp pure_).1
    obtain ⟨h,values,graph⟩ := resolved pick
    have moved := visit visited (first.copy h.1)
    obtain ⟨valid,keep,roots,entry⟩ := ih ok moved.valid
    have origin := h.2.trans (moved.extends_.trans keep)
    refine ⟨valid,origin,?_,?_⟩
    · exact List.forall_mem_cons.mpr ⟨⟨_,selected pick,keep.keep moved.present⟩,roots⟩
    rw [entry.kept moved.present]
    simpa only [Entry,h.1.2,values,graph] using moved.entry

structure Loaded (tab : Table) (choices : Implementations) (dir : FilePath) (paths : List FilePath) (texts : Texts) : Prop where
  received : Received tab texts
  unique : (texts.map Prod.fst).Nodup
  requested : Roots choices dir paths texts

theorem Loaded.consistent (h : Loaded tab choices dir paths texts) : consistent tab texts := h.received.consistent

private theorem publish (recorded : Recorded tab s) (every : Roots choices dir paths s.texts) :
    Loaded tab choices dir paths s.texts.reverse := by
  refine ⟨by simpa [Received] using recorded.received,?_,?_⟩
  · rw [List.map_reverse]
    exact (List.reverse_perm _).nodup_iff.mpr recorded.distinct
  · simpa [Roots,has] using every

def lookup (supplied : Texts) := Std.HashMap.ofList supplied.reverse

abbrev Frames := Std.HashMap String Vive.Surface.Frame.Pending

structure Metadata (frames : Frames) (out : Files) : Prop where
  prepared : out.preparedFrames = ∅
  mapped : ∀ key, slots out key = (frames[key]?,none) ∨ placed out.texts key

private theorem original {frames : Frames} (h : Extends {frames} s) :
    Metadata frames {s.toFiles with texts := s.texts.reverse} := by
  refine ⟨h.prepared,?_⟩
  intro key
  rcases h.module_ key with old | current
  · left
    change slots s.toFiles key = (frames[key]?,none)
    simpa [slots] using old
  · right; simpa [placed] using current

/-- Every requested root is present with the selected canonical or
    implementation path. A supplied text takes precedence wherever
    its physical path enters the recursive Core import traversal. -/
theorem capture_all (ok : Returned (captureRoots paths supplied_ choices frames) u out v) :
    ∃ dir start, Returned IO.currentDir u dir start ∧ Loaded (lookup supplied_) choices dir paths out.texts ∧ Metadata frames out := by
  obtain ⟨snapshot,_,captured,ret⟩ := then_.mp ok
  cases (given.mp ret).1
  obtain ⟨dir,_,read,ok⟩ := then_.mp captured
  obtain ⟨s,_,scan,ok⟩ := then_.mp ok
  cases (given.mp ok).1
  obtain ⟨valid,extension,all,_⟩ := walk scan (Recorded.empty rfl rfl)
  exact ⟨_,_,read,publish valid all,original extension⟩

theorem capture (ok : Returned (captureRoots paths supplied_ choices frames) u out v) :
    ∃ dir start, Returned IO.currentDir u dir start ∧ Loaded (lookup supplied_) choices dir paths out.texts := by
  obtain ⟨dir,start,located,loaded,_⟩ := capture_all ok
  exact ⟨dir,start,located,loaded⟩

theorem loadRoots (ok : Returned (Vive.Source.loadRoots ps texts choices frames seed name types) u files v) :
    ∃ dir start, Returned IO.currentDir u dir start ∧ Loaded (lookup texts) choices dir ps files.texts := by
  obtain ⟨base,_,roots,finish⟩ := then_.mp ok
  obtain ⟨dir,start,directory,inputs⟩ := capture roots
  rw [Captured.bound (lifted.mp finish).1]
  exact ⟨dir,start,directory,inputs⟩

/-- Seeded capture preserves the same physical overlay and obtains its
    value contracts by admitting the caller's original lexical graph. -/
theorem loadEntry (ok : Returned (Vive.Source.loadEntry path texts graph) u (files,values) v) :
    (∃ dir start, Returned IO.currentDir u dir start ∧ Loaded (lookup texts) {} dir [path] files.texts) ∧
      ∀ f, values = some f → ∃ g, graph = some g ∧ FromGraph g f := by
  unfold Vive.Source.loadEntry at ok
  cases graph with
  | none =>
    obtain ⟨_,_,read,done⟩ := then_.mp ok
    cases (given.mp done).1
    exact ⟨loadRoots read,by simp⟩
  | some g =>
    obtain ⟨_,_,captured,finish⟩ := then_.mp ok
    obtain ⟨_,bound,done⟩ := before.mp finish
    cases (given.mp done).1
    obtain ⟨dir,_,directory,run⟩ := then_.mp captured
    obtain ⟨s,_,scan,ret⟩ := then_.mp run
    cases (given.mp ret).1
    obtain ⟨valid,_,roots,entry⟩ := walk scan (Recorded.empty rfl rfl)
    refine ⟨⟨_,_,directory,?_⟩,?_⟩
    · rw [Captured.bound bound]; exact publish valid roots
    intro f hit
    rcases entry with absent | ⟨_,supplied⟩
    · cases absent.symm.trans hit
    exact ⟨_,rfl,supplied _ _ rfl hit⟩

end Capture

end ViveProofs.Diagnostics.Editor
