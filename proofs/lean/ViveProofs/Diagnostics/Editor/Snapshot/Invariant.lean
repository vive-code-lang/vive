-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Snapshot.Read

/-! Each context of raw source capture keeps a unique input text per canonical path. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Capture
open Vive.Source
open Returned

def has (files : Texts) (key : String) := key ∈ files.map Prod.fst

theorem has_iff : has files path ↔ ∃ text, (path,text) ∈ files := by
  simp [has,List.mem_map]

structure Recorded (tab : Table) (s : Snapshot) : Prop where
  received : Received tab s.texts
  index : ∀ path, path ∈ s.seen ↔ has s.texts path
  distinct : (s.texts.map Prod.fst).Nodup

theorem Recorded.text (h : Recorded tab s) : consistent tab s.texts := h.received.consistent

theorem Recorded.empty {s : Snapshot} (seen : s.seen = ∅) (keys : s.texts = []) : Recorded tab s :=
  ⟨by simp [keys,Received],by simp [seen,keys,has],by simp [keys]⟩

def Same (x y : Snapshot) := y.seen = x.seen ∧ y.texts = x.texts

theorem Recorded.copy (h : Recorded tab x) (same : Same x y) : Recorded tab y :=
  ⟨by rw [same.2];exact h.received,by rw [same.1,same.2];exact h.index,by rw [same.2];exact h.distinct⟩

def add (s : Snapshot) (path text : String) : Snapshot := {s with seen := s.seen.insert path, texts := (path,text) :: s.texts}

theorem Recorded.new {text : String} (h : Recorded tab s) (unseen : ¬s.seen.contains key) (value : Reading tab key text) :
    Recorded tab (add s key text) := by
  refine ⟨List.forall_mem_cons.mpr ⟨value,h.received⟩,?_,?_⟩
  · intro path
    change path ∈ s.seen.insert key ↔ path ∈ key :: s.texts.map Prod.fst
    rw [Std.HashSet.mem_insert,beq_iff_eq,List.mem_cons,h.index path]
    exact or_congr eq_comm Iff.rfl
  · exact List.nodup_cons.mpr ⟨fun bad => unseen ((h.index _).mpr bad),h.distinct⟩

end Capture

end ViveProofs.Diagnostics.Editor
