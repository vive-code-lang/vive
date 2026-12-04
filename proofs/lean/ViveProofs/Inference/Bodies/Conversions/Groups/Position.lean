-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Groups.Language
import ViveProofs.Inference.Bodies.Setup.Position

/-! The common positions of raw and selected source
    families correspond respectively to the shared
    forest before and after applying defaults. -/
namespace ViveProofs.Inference.Bodies.Conversions.Groups
open Vive.Surface Vive.Surface.Elaboration Unification

open Setup (Known position)
open Headers (readPosition)
open Inference (Alternatives)

def Raw (prior : World → Prop) (rule : Policy World Unit) (w : World) :=
  prior w ∧ ∃ hs ds, rule w ((),hs) ds

def Typed (prior : World → Prop) (rule : Policy World Unit) (w : World) :=
  prior w ∧ ∃ ds, resolved prior rule w () ds

def Required (family : World → Prop) (a : Headers.Address) (ty : Ty) := ∀ w, family w → position a w = some ty

theorem positions {q z : Problem} (valid : Valid z.store) (sig : z.signatures = q.signatures) :
    Known z = Required (Inference.Alternatives z (world q)) := by
  funext a t
  apply propext
  have key : ∀ σ, position a (world q σ) = (Headers.reference z a).map σ := by
    intro σ; rw [Setup.position_map,Setup.lookup_same sig]
  unfold Known readPosition Required Inference.Alternatives
  cases slot : Headers.reference z a with
  | none =>
    obtain ⟨σ,m⟩ := (represents_model valid).satisfiable
    constructor
    · intro bad; cases bad
    intro h
    simpa [key,slot] using h _ ⟨σ,m,rfl⟩
  | some i =>
    change (z.store.typeOf i).1 = some t ↔ _
    rw [(represents_model valid).typeOf]
    constructor
    · rintro h _ ⟨σ,m,rfl⟩; simp [key,slot,h σ m]
    · intro h σ m; simpa [key,slot] using h _ ⟨σ,m,rfl⟩

variable {law : Policy World Unit} (h : Issued (ignored α) q (world q) law v z cs hs phase) (scope_ : Captures q.store.size (world q))
include h scope_

theorem raw : Inference.Alternatives z (world q) = Raw (Inference.Alternatives q (world q)) law := by
  funext w; apply propext
  constructor
  · rintro ⟨σ,m,rfl⟩;exact ⟨⟨σ,h.move.models m,rfl⟩,_,_,h.sound m⟩
  · rintro ⟨⟨σ,m,rfl⟩,k,ds,p⟩
    obtain ⟨τ,ok,eq,_⟩ := h.complete m p
    exact ⟨τ,ok,scope_ _ _ eq⟩

theorem raw_positions : Known z = Required (Raw (Inference.Alternatives q (world q)) law) := by
  rw [positions h.move.ready.valid h.move.signatures,raw h scope_]

variable (init : FreshBody q) (close_ : solveConstraints z = .ok () out)
include init close_

omit scope_ in
theorem forests : Represents out.store (models z) :=
  representation h.move.ready.valid (h.move.same.needs.trans init.noRequirements) (h.records.allocated init.noHints h.scoped) close_

theorem typed : Inference.Alternatives out (world q) = Typed (Inference.Alternatives q (world q)) law := by
  have rep := forests h init close_
  funext w; apply propext
  constructor
  · rintro ⟨σ,m,rfl⟩
    have n := (rep.models σ).mp m
    exact ⟨⟨σ,h.move.models n.1,rfl⟩,_,h.chosen init.noHints n⟩
  · rintro ⟨⟨σ,m,rfl⟩,ds,p⟩
    obtain ⟨τ,ok,eq,_⟩ := h.extends_ init.noHints m p
    exact ⟨τ,(rep.models _).mpr ok,scope_ _ _ eq⟩

theorem final_positions : Known out = Required (Typed (Inference.Alternatives q (world q)) law) := by
  have sig := (Persistence.solve_keeps.success close_).signatures.trans h.move.signatures
  rw [positions (forests h init close_).valid sig,typed h scope_ init close_]

end ViveProofs.Inference.Bodies.Conversions.Groups
