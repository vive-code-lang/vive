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

def rendered (docs : Texts) : Texts :=
  docs.map fun (key,text) => (key,(Comments.inspect text).render text)

theorem rendered_keys : (rendered docs).map Prod.fst = docs.map Prod.fst := by
  simp [rendered,List.map_map,Function.comp_def]

structure Recorded (tab : Table) (s : Snapshot) : Prop where
  received : Received tab s.sourceTexts
  index : ∀ path, path ∈ s.seen ↔ has s.sourceTexts path
  distinct : (s.sourceTexts.map Prod.fst).Nodup
  lexical : s.texts = rendered s.sourceTexts

theorem Recorded.text (h : Recorded tab s) : consistent tab s.sourceTexts := h.received.consistent

theorem Recorded.empty {s : Snapshot} (seen : s.seen = ∅) (keys : s.sourceTexts = []) (lex : s.texts = []) :
    Recorded tab s :=
  ⟨by simp [keys,Received],by simp [seen,keys,has],by simp [keys],by rw [lex,keys];rfl⟩

structure Same (x y : Snapshot) : Prop where
  index : y.seen = x.seen
  source : y.sourceTexts = x.sourceTexts
  lexical : y.texts = x.texts

theorem Recorded.copy (h : Recorded tab x) (same : Same x y) : Recorded tab y := by
  constructor
  · rw [same.source]; exact h.received
  · rw [same.index,same.source]; exact h.index
  · rw [same.source]; exact h.distinct
  · rw [same.lexical,same.source]; exact h.lexical

def add (s : Snapshot) (path text : String) : Snapshot :=
  {s with seen := s.seen.insert path,sourceTexts := (path,text) :: s.sourceTexts,
          texts := (path,(Comments.inspect text).render text) :: s.texts}

theorem Recorded.new {text : String} (h : Recorded tab s) (unseen : ¬s.seen.contains key) (value : Reading tab key text) :
    Recorded tab (add s key text) := by
  refine ⟨List.forall_mem_cons.mpr ⟨value,h.received⟩,?_,?_,?_⟩
  · intro path
    change path ∈ s.seen.insert key ↔ path ∈ key :: s.sourceTexts.map Prod.fst
    rw [Std.HashSet.mem_insert,beq_iff_eq,List.mem_cons,h.index path]
    exact or_congr eq_comm Iff.rfl
  · exact List.nodup_cons.mpr ⟨fun bad => unseen ((h.index _).mpr bad),h.distinct⟩
  · simp only [add,rendered,List.map_cons,h.lexical]

end Capture

end ViveProofs.Diagnostics.Editor
