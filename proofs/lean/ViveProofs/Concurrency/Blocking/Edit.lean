-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Tree

/-! # Updating the selected actor

    Creation installs two new leaves under the parked caller.
    Collection removes exactly those leaves. The map outside the
    selected subtree keeps the same cursors in either transition. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

def Leaf (t : Task) := ∀ bit rest, locate (bit::rest) t = none

theorem Leaf.active : Leaf (.active a) := fun _ _ => rfl
theorem Leaf.done : Leaf (.returned stop grant banks) := fun _ _ => rfl

theorem Patch.actors (h : Patch who t w v) (same : v.actors = next.actors) : Patch who t w next := by
  obtain ⟨tree,outside⟩ := h
  constructor
  · intro key; rw [←same]; exact tree key
  · intro key out; rw [←same]; exact outside key out

theorem Aligned.edit (h : Aligned who (.active a) v) (next : Cursor Live) (last : Leaf t)
    (same : cursor next = mark t) : Patch who t v (Progress.update v who next) := by
  have hit := h.running
  constructor
  · intro key
    rw [Actors.update hit]
    cases key with
    | nil => simp [same,locate]
    | cons b tail =>
      rw [last b tail]
      simpa [locate] using h (b::tail)
  · intro k out
    rw [Actors.update hit,if_neg out.member]

theorem Aligned.spawn (h : Aligned who (.active a) v) (site : Parallel.site a.frame.proc a.frame.pc = .ok f)
    (held : park (live a) f = live parent) (l r : Activation) :
    Patch who (.joining parent f cut (.active l) (.active r)) v (Progress.spawn v who (live a) (live l) (live r)) := by
  have hit := h.running
  constructor
  · intro key
    rw [Actors.spawn hit]
    cases key with
    | nil =>
      change Parallel.site (live a).frame.proc (live a).frame.pc = .ok f at site
      simp [Actors.own,cursor,site,locate,mark,held]
    | cons b tail =>
      cases tail with
      | nil => cases b <;> simp [locate,cursor,mark]
      | cons d rest =>
        cases b
        · simpa [locate] using h (false::d::rest)
        · simpa [locate] using h (true::d::rest)
  · intro k out
    rw [Actors.spawn hit,if_neg (out [true]),if_neg (out [false]),if_neg out.member]

theorem Aligned.join (h : Aligned who (.joining a f cut (.returned b lh lb) (.returned c rh rb)) v) (next : Activation) :
    Patch who (.active next) v (Progress.resume v who (live next)) := by
  obtain ⟨_,hit,_⟩ := h.parked
  constructor
  · intro key
    rw [Actors.resume hit]
    cases key with
    | nil => simp [locate,mark,cursor]
    | cons b tail =>
      cases tail with
      | nil => cases b <;> simp [locate]
      | cons d rest =>
        cases b
        · simpa [locate] using h (false::d::rest)
        · simpa [locate] using h (true::d::rest)
  · intro k out
    have miss : ¬(k = who ++ [true] ∨ k = who ++ [false]) := fun eq => eq.elim (out [true]) (out [false])
    rw [Actors.resume hit,if_neg out.member,if_neg miss]

theorem entry (init : Activation) : Aligned [] (.active init) {actors := [([],.run (live init))]} := by
  intro key
  cases key <;> simp [mark,cursor,locate]

end ViveProofs.Concurrency.Blocking
