-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Snapshot.Invariant

/-! Proof that each generated module is selected by a rich source at its own physical path. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Capture
open Vive.Source
open Returned

def slots (fs : Files) (k : String) := (fs.frames[k]?,fs.surfaceModules[k]?)
def rich (text : String) := isSurface text || Vive.Surface.Frame.explicitModule text
def placed (texts : Texts) (key : String) := ∃ text, (key,text) ∈ texts ∧ rich text

/-- The raw inventory grows in reverse traversal order. A new frame
    or brace module was selected by the text at its own physical path. -/
structure Extends (x y : Snapshot) : Prop where
  added : ∃ fresh, y.texts = fresh ++ x.texts
  prepared : y.preparedFrames = x.preparedFrames
  module_ : ∀ k, slots y.toFiles k = slots x.toFiles k ∨ placed y.texts k

theorem Extends.unchanged {x y : Snapshot} (r : y.texts = x.texts) (p : y.preparedFrames = x.preparedFrames)
    (m : ∀ k, slots y.toFiles k = slots x.toFiles k) : Extends x y :=
  ⟨⟨[],r⟩,p,fun k => .inl (m k)⟩

theorem Extends.refl (s : Snapshot) : Extends s s := .unchanged rfl rfl (fun _ => rfl)

theorem Extends.trans (h : Extends x y) (next : Extends y z) : Extends x z := by
  obtain ⟨xs,a⟩ := h.added
  obtain ⟨ys,b⟩ := next.added
  refine ⟨⟨ys ++ xs,by rw [b,a,List.append_assoc]⟩,next.prepared.trans h.prepared,?_⟩
  intro k
  rcases next.module_ k with same | current
  · rcases h.module_ k with old | ⟨src,mem,enabled⟩
    · exact .inl (same.trans old)
    exact .inr ⟨src,by rw [b];exact List.mem_append_right _ mem,enabled⟩
  · exact .inr current

theorem Extends.keep (h : Extends x y) (old : has x.texts path) : has y.texts path := by
  obtain ⟨more,eq⟩ := h.added
  simp [has,eq] at *
  exact .inr old

theorem Extends.add (s : Snapshot) (name text : String) : Extends s (Capture.add s name text) :=
  ⟨⟨[(name,text)],rfl⟩,rfl,fun _ => .inl rfl⟩

abbrev Update (x y : Snapshot) := Same x y ∧ Extends x y

theorem resolved (run : Returned (Snapshot.resolve base choices req site bundled) u (next,selected) v) :
    Update base next ∧ next.entryValues? = base.entryValues? ∧ next.entryGraph? = base.entryGraph? := by
  obtain ⟨physical,_,_,run⟩ := then_.mp run
  simp only [proceed] at run
  split at run <;> obtain ⟨eq,_⟩ := given.mp run <;> cases (Prod.mk.inj eq).1
  all_goals exact ⟨⟨⟨rfl,rfl⟩,.unchanged rfl rfl (fun _ => rfl)⟩,rfl,rfl⟩

theorem Update.edge {x y : Snapshot} (h : Update x y) (deps) : Update x {y with dependencies := deps} :=
  ⟨h.1,h.2.added,h.2.prepared,h.2.module_⟩

private theorem update {base out : Snapshot} (same : Same base out) (prepared : out.preparedFrames = base.preparedFrames)
    (current : placed base.texts path) (outside : ∀ k, path ≠ k → slots out.toFiles k = slots base.toFiles k) :
    Update base out := by
  refine ⟨same,⟨⟨[],same.2⟩,prepared,?_⟩⟩
  intro k
  by_cases key : path = k
  · rw [←key,same.2]; exact .inr current
  · exact .inl (outside k key)

theorem Update.linked {s : Snapshot} (current : placed s.texts key) (m) :
    Update s {s with surfaceModules := s.surfaceModules.insert key m} := by
  refine update ⟨rfl,rfl⟩ rfl current ?_
  intro name neq
  simp [slots,Std.HashMap.getElem?_insert,neq]

theorem Update.framed {s : Snapshot} (current : placed s.texts key) (m) (front) :
    Update s {s with frames := s.frames.insert key m,entryValues? := front} := by
  refine update ⟨rfl,rfl⟩ rfl current ?_
  intro name neq
  simp [slots,Std.HashMap.getElem?_insert,neq]

theorem parsed (run : Returned (Snapshot.parseImports path base text tab imported) s (out,imports,values) t)
    (present : (path.toString,text) ∈ base.texts) :
    Update base out ∧ out.entryValues? = base.entryValues? ∧
      ∀ g, values = some g → rich text ∧ (base.entryGraph? = none ∨ base.entryGraph? = some g) := by
  simp only [Snapshot.parseImports,Snapshot.withImports,proceed] at run
  split at run
  · rename_i enabled
    have preamble : rich text := (Bool.and_eq_true_iff.mp enabled).2
    have current : placed base.texts path.toString := ⟨text,present,preamble⟩
    cases seed : base.entryGraph? <;> simp only [seed] at run
    all_goals repeat' first
      | (cases (given.mp run).1
         refine ⟨?_,rfl,?_⟩
         rotate_left
         · intro g eq
           cases eq
           all_goals first | exact ⟨preamble,.inl rfl⟩ | exact ⟨preamble,.inr rfl⟩
         refine update (base := base) ?_ ?_ current ?_
         · exact ⟨rfl,rfl⟩
         · rfl
         intro key neq
         simp [slots,Std.HashMap.getElem?_insert,neq])
      | obtain ⟨_,_,_,run⟩ := then_.mp run
      | simp only [proceed] at run
      | split at run
  · obtain ⟨out_,rest⟩ := Prod.mk.inj (given.mp run).1
    cases out_
    cases (Prod.mk.inj rest).2
    exact ⟨⟨⟨rfl,rfl⟩,.unchanged rfl rfl (fun _ => rfl)⟩,rfl,by simp⟩

end Capture

end ViveProofs.Diagnostics.Editor
