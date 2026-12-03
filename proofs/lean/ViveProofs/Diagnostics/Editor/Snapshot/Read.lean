-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Execution
import Vive.Source.Module
import ViveProofs.Text.UTF8

/-! Each received physical document is a supplied text or the exact UTF-8 bytes returned by the regular-file reader. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Capture
open Vive.Source
open Returned

abbrev Table := Std.HashMap String String

def provided (tab : Table) (key value : String) := ∀ t, tab[key]? = some t → value = t

def consistent (tab : Table) (files : Texts) := ∀ pair ∈ files, provided tab pair.1 pair.2

theorem supplied {path : System.FilePath} {tab : Table} (hit : tab[path.toString]? = some text) :
    Snapshot.fetch path tab at_ = pure text := by simp [Snapshot.fetch,hit]

theorem loaded (returned : Returned (Snapshot.fetch path tab at_) s text t) : provided tab path.toString text := by
  intro expected hit
  rw [supplied hit,given] at returned
  exact returned.1.symm

theorem read_success (ok : Returned (readAt path site action) u x v) : Returned action u x v := by
  unfold readAt Returned at ok
  change EStateM.tryCatch action _ u = .ok x v at ok
  unfold EStateM.tryCatch at ok
  cases r : action u <;> rw [r] at ok
  · exact r.trans ok
  · contradiction

def Reading (tab : Table) (path text : String) :=
  ∃ loc u v, Returned (Snapshot.fetch path tab loc) u text v

def Received (tab : Table) (docs : Texts) := ∀ pair ∈ docs, Reading tab pair.1 pair.2

theorem Received.consistent (r : Received tab docs) : consistent tab docs := by
  intro pair mem
  obtain ⟨_,_,_,run⟩ := r _ mem
  exact loaded run

theorem Reading.congr (read : Reading tab path src) (same : tab[path]? = next[path]?) : Reading next path src := by
  obtain ⟨loc,u,v,run⟩ := read
  refine ⟨loc,u,v,?_⟩
  unfold Snapshot.fetch at run ⊢
  change tab[(System.FilePath.mk path).toString]? = next[(System.FilePath.mk path).toString]? at same
  rw [same] at run
  exact run

/-- The exact bytes returned by the external file read. -/
def Bytes (path text : String) := ∃ u v, Returned (Vive.Source.readRegularFile path) u text.toUTF8 v

theorem Reading.bytes {tab : Table} {path : String} (read : Reading tab path src) (absent : tab[path]? = none) : Bytes path src := by
  obtain ⟨loc,u,v,run⟩ := read
  unfold Snapshot.fetch at run
  change tab[(System.FilePath.mk path).toString]? = none at absent
  rw [absent] at run
  have step := read_success run
  obtain ⟨data,t,raw,rest⟩ := then_.mp step
  split at rest <;> try contradiction
  rename_i text ok
  cases (given.mp rest).1
  have same := Text.UTF8.fromUTF8_iff.mp ok
  exact ⟨_,_,same.symm ▸ raw⟩

end Capture

end ViveProofs.Diagnostics.Editor
