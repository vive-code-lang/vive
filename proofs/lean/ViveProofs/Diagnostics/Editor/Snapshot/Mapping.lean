-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Snapshot.Invariant

/-! File capture accumulates text and preserves prepared declarations. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Capture
open Vive.Source
open Returned

structure Extends (x y : Snapshot) : Prop where
  added : ∃ fresh, y.sourceTexts = fresh ++ x.sourceTexts
  prepared : y.preparedFrames = x.preparedFrames

theorem Extends.unchanged {x y : Snapshot} (r : y.sourceTexts = x.sourceTexts) (p : y.preparedFrames = x.preparedFrames) : Extends x y :=
  ⟨⟨[],r⟩,p⟩

theorem Extends.refl (s : Snapshot) : Extends s s := .unchanged rfl rfl

theorem Extends.trans (h : Extends x y) (next : Extends y z) : Extends x z := by
  obtain ⟨xs,a⟩ := h.added
  obtain ⟨ys,b⟩ := next.added
  exact ⟨⟨ys ++ xs,by rw [b,a,List.append_assoc]⟩,next.prepared.trans h.prepared⟩

theorem Extends.keep (h : Extends x y) (old : has x.sourceTexts path) : has y.sourceTexts path := by
  obtain ⟨more,eq⟩ := h.added
  simp [has,eq] at *
  exact .inr old

theorem Extends.add (s : Snapshot) (name text : String) : Extends s (Capture.add s name text) :=
  ⟨⟨[(name,text)],rfl⟩,rfl⟩

abbrev Update (x y : Snapshot) := Same x y ∧ Extends x y

theorem resolved (run : Returned (Snapshot.resolve base choices req site bundled) u (next,selected) v) :
    Update base next := by
  obtain ⟨physical,_,_,run⟩ := then_.mp run
  simp only [proceed] at run
  split at run <;> obtain ⟨eq,_⟩ := given.mp run <;> cases (Prod.mk.inj eq).1
  all_goals exact ⟨⟨rfl,rfl,rfl⟩,.unchanged rfl rfl⟩

theorem Update.edge {x y : Snapshot} (h : Update x y) (deps) {library?} :
    Update x {y with dependencies := deps, library?} :=
  ⟨⟨h.1.index,h.1.source,h.1.lexical⟩,h.2.added,h.2.prepared⟩

end Capture

end ViveProofs.Diagnostics.Editor
