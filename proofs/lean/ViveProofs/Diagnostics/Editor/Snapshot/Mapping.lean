-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Snapshot.Invariant

/-! File capture accumulates text and preserves prepared declarations. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Capture
open Vive.Source
open Returned

def slots (fs : Files) (k : String) := (fs.frames[k]?,fs.surfaceModules[k]?)
structure Extends (x y : Snapshot) : Prop where
  added : ∃ fresh, y.texts = fresh ++ x.texts
  prepared : y.preparedFrames = x.preparedFrames
  module_ : ∀ k, slots y.toFiles k = slots x.toFiles k

theorem Extends.unchanged {x y : Snapshot} (r : y.texts = x.texts) (p : y.preparedFrames = x.preparedFrames)
    (m : ∀ k, slots y.toFiles k = slots x.toFiles k) : Extends x y :=
  ⟨⟨[],r⟩,p,m⟩

theorem Extends.refl (s : Snapshot) : Extends s s := .unchanged rfl rfl (fun _ => rfl)

theorem Extends.trans (h : Extends x y) (next : Extends y z) : Extends x z := by
  obtain ⟨xs,a⟩ := h.added
  obtain ⟨ys,b⟩ := next.added
  refine ⟨⟨ys ++ xs,by rw [b,a,List.append_assoc]⟩,next.prepared.trans h.prepared,?_⟩
  exact fun k => (next.module_ k).trans (h.module_ k)

theorem Extends.keep (h : Extends x y) (old : has x.texts path) : has y.texts path := by
  obtain ⟨more,eq⟩ := h.added
  simp [has,eq] at *
  exact .inr old

theorem Extends.add (s : Snapshot) (name text : String) : Extends s (Capture.add s name text) :=
  ⟨⟨[(name,text)],rfl⟩,rfl,fun _ => rfl⟩

abbrev Update (x y : Snapshot) := Same x y ∧ Extends x y

theorem resolved (run : Returned (Snapshot.resolve base choices req site bundled) u (next,selected) v) :
    Update base next := by
  obtain ⟨physical,_,_,run⟩ := then_.mp run
  simp only [proceed] at run
  split at run <;> obtain ⟨eq,_⟩ := given.mp run <;> cases (Prod.mk.inj eq).1
  all_goals exact ⟨⟨rfl,rfl⟩,.unchanged rfl rfl (fun _ => rfl)⟩

theorem Update.edge {x y : Snapshot} (h : Update x y) (deps) : Update x {y with dependencies := deps} :=
  ⟨h.1,h.2.added,h.2.prepared,h.2.module_⟩

end Capture

end ViveProofs.Diagnostics.Editor
