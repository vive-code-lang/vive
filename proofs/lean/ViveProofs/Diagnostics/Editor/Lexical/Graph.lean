-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Lexical.Disk
import ViveProofs.Parser.Capture.Origins

/-! Every declared module and lexical label in a successful IO graph has its unique source file. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Lexical
open Vive.Analysis.IOOrder (Fallible)

open Vive.Surface ModuleGraph.Traversal
open scoped Vive.Analysis.IOOrder
open ViveProofs.Parser.Capture (Index)
open Passed

def Root (us : Array UnitSource) (label : String) := ∃ u, us[0]? = some u ∧ u.label = label

private theorem Root.push (h : Root us label) : Root (us.push v) label := by
  obtain ⟨u,hit,same⟩ := h
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp hit
  exact ⟨u,by rw [Array.getElem?_push_lt bound,eq],same⟩

def Labels (files : Array (String × String)) (units : Array UnitSource) :=
  ∀ p ∈ files, ∃ u ∈ units, u.path = p.2

private theorem Labels.track (h : Labels fs us) (member : u ∈ us) (same : u.path = path) : Labels (fs.push (label,path)) us := by
  intro f mem
  rcases Array.mem_push.mp mem with prev|rfl
  · exact h f prev
  · exact ⟨u,member,same⟩

private theorem Labels.plus (h : Labels fs us) : Labels (fs.push (u.label,u.path)) (us.push u) := by
  intro k mem
  rcases Array.mem_push.mp mem with prior|rfl
  · obtain ⟨x,hx,eq⟩ := h _ prior
    exact ⟨x,Array.mem_push.mpr (.inl hx),eq⟩
  · exact ⟨u,Array.mem_push.mpr (.inr rfl),rfl⟩

def Sourced (r : Reader Fallible) (units : Array UnitSource) := ∀ u ∈ units, Nonempty (Input r u)

/-- The companion under each module name is the one produced by its own parser. -/
def Parsed (units : Array UnitSource) (frames : ViveProofs.Parser.Capture.Frames) :=
  ∀ u ∈ units, readGraphUnit u.label u.source u.path = .ok (u.parsed,frames[u.parsed.name.text]?)

private theorem Parsed.publish (idx : Index s) (prior : Parsed s.units s.frames)
    (fresh : ¬s.byName.contains unit.parsed.name.text) (src : Input r unit) :
    let next := s.publish unit src.frame src.doc.original deps
    Parsed next.units next.frames := by
  dsimp only
  intro v mem
  rcases Array.mem_push.mp mem with old|eq
  · rw [idx.kept fresh old]
    exact prior v old
  · subst v
    rw [idx.created fresh]
    exact src.parsed

private structure Ready (r : Reader Fallible) (entry : String) (s : ReadState) : Prop where
  index : Index s
  source : Backing r s.units s.disk
  parsed : Parsed s.units s.frames
  labels : Labels s.fileNames s.units
  first : s = initial entry ∨ Root s.units entry

private theorem Ready.seed : Ready r key (initial key) := ⟨.initial,.empty,by simp [Parsed,initial],by simp [Labels,initial],.inl rfl⟩

private theorem Ready.after (h : Ready r key s) (change : Event r s (.yield t)) : Ready r key t := by
  cases change with
  | close next =>
    refine ⟨h.index.complete,h.source,h.parsed,h.labels,.inr ?_⟩
    rcases h.first with rfl|first
    · simp [initial] at next
    · exact first
  | share next found =>
    obtain ⟨mem,id_⟩ := h.index.source found
    refine ⟨h.index.track,h.source,h.parsed,h.labels.track mem id_,.inr ?_⟩
    rcases h.first with rfl|first
    · simp [initial] at found
    · exact first
  | publish source next fresh name deps =>
    refine ⟨h.index.track.publish fresh name,h.source.add source (h.index.unseen fresh),
      Parsed.publish h.index.track h.parsed name source,h.labels.plus,.inr ?_⟩
    rcases h.first with rfl|first
    · have id_ := (Step.openFile.inj (List.cons.inj next).1).1
      exact ⟨_,rfl,id_.symm⟩
    · exact first.push

private theorem complete (steps : Steps (ModuleGraph.Traversal.advance r) s u t v) (h : Ready r key s) :
    Ready r key t ∧ Root t.units key := by
  induction steps with
  | done stop =>
    cases advance stop with
    | done nothing =>
      refine ⟨h,?_⟩
      rcases h.first with rfl|first
      · contradiction
      · exact first
  | next moved _ ih => exact ih (h.after (advance moved))

structure Closure (r : Reader Fallible) (entry : String) (g : ModuleGraph) : Prop where
  backing : Backing r g.modules g.disk
  parsed : Parsed g.modules g.frames
  labels : Labels g.logicalFiles g.modules
  paths : (g.modules.toList.map UnitSource.path).Nodup
  names : (g.modules.toList.map (·.parsed.name.text)).Nodup
  first : Root g.modules entry
  name : g.root = g.modules[0]!.parsed.name.text

theorem Closure.sources (h : Closure r key g) : Sourced r g.modules := by
  intro unit mem
  obtain ⟨s,_⟩ := h.backing.original unit mem
  exact ⟨s⟩

theorem collect {r : Reader (ExceptT String IO)} (run : Passed (ModuleGraph.Traversal.collect r key) u g v) :
    Closure r key g := by
  obtain ⟨state,_,walk,done⟩ := bind_iff.mp run
  cases (given.mp done).1
  obtain ⟨ready,root⟩ := complete (loop_iff.mp walk) Ready.seed
  exact ⟨ready.source,ready.parsed,ready.labels,ready.index.pathsUnique,ready.index.namesUnique,root,rfl⟩

end Lexical

end ViveProofs.Diagnostics.Editor
