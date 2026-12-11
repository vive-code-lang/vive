-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.State

/-! The lexical expression witness supplies a compatible
    discovery probe. Its value is realizable and every model
    of the resulting forest admits a corresponding typing. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Snapshot probe)
open Discovery (Relation language width)
open Declarations (Accepts)

structure Sample (q : Snapshot old) (σ : Assignment) (pair : Var × Snapshot old) (t : Ty) (law : Relation Ty) : Prop where
  read : Discovery.Reads q pair law
  value : law σ t

theorem Sample.extends_ (h : Sample q σ pair t law) (info : Input plan q) (init : Satisfied q σ) :
    ∃ τ, Extension q pair.2 σ τ ∧ τ pair.1 = t := by
  obtain ⟨τ,fit,agree,val⟩ := h.read.complete σ _ init.1 h.value
  exact ⟨τ,.after h.read.grows info.edges init fit agree,val⟩

theorem Sample.reflect (h : Sample q σ pair t law) (init : Satisfied q σ) (other : Discovery.fits pair.2 τ) :
    law τ (τ pair.1) := h.read.sound ⟨σ,t,init.1,h.value⟩ τ other

theorem Sample.progress (h : Sample q σ pair t law) (info : Input plan q) : Progress plan q pair.2 :=
  info.after h.read.grows h.read.locals

theorem Sample.same (h : Sample q σ pair t law) : view pair.2 = view q := Replacements.same h.read.grows.language h.read.locals

theorem Sample.trace (h : Sample q σ pair t law) (begin_ : Start plan q σ w) :
    Trace plan q pair.2 σ w (fun τ => law τ (τ pair.1)) := by
  obtain ⟨τ,ext,_⟩ := h.extends_ begin_.input begin_.satisfies
  exact ⟨h.progress begin_.input,⟨τ,ext,ext.places begin_.input h.same begin_.places⟩,fun _ m => h.reflect begin_.satisfies m.1⟩

variable {q : Snapshot old} (h : Start plan q σ w) (form : Term plan.allowed e) (term : Conversions.Value plan.target path w e t ks ds)
include h form term

omit form in
private theorem candidate : Reads plan q w path e σ t := by
  unfold Reads
  rw [h.places]
  exact ⟨_,_,term⟩

private theorem probes : Discovery.Generates (language q) (keys q) e :=
  h.input.probe form (show Conversions.Value plan.target path (view q σ w) e t ks ds from h.places.symm ▸ term)

theorem free : Sample q σ (probe e none false q) t (Reads plan q w path e) := by
  have probe_ := probes h form term q h.input.inputs none (by simp [Discovery.Allocated]) false
  rw [reads (w := w) (path := path) h.input form] at probe_
  exact ⟨probe_.congr (by simp [Discovery.Matches]),candidate h term⟩

theorem against_slot (hi : i < width q) (eq : σ i = t) (deferTag : Bool) :
    Sample q σ (probe e (some i) deferTag q) t (fun τ u => Reads plan q w path e τ u ∧ τ i = u) := by
  have probe_ := probes h form term q h.input.inputs (some i) (by simpa [Discovery.Allocated]) deferTag
  rw [reads (w := w) (path := path) h.input form] at probe_
  exact ⟨probe_.congr (by simp [Discovery.Matches]),candidate h term,eq⟩

omit h form term in
def asType (q : Snapshot old) (e : Expr) (t : Ty) :=
  let pair := PrivateInputs.allocate (some t) q
  probe e (some pair.1) false pair.2

theorem against_type : Sample q σ (asType q e t) t (fun τ u => Reads plan q w path e τ u ∧ u = t) := by
  have probe_ := Discovery.Generates.freshRead (probes h form term) h.input.inputs (some t) false
  rw [reads (w := w) (path := path) h.input form] at probe_
  exact ⟨probe_.congr (by simp [Discovery.FromAnchor]),candidate h term,rfl⟩

theorem annotated (note : Blocks.Accepts q.types b ann t) :
    Sample q σ (Discovery.initialized e ann q) t
      (fun τ u => Reads plan q w path e τ u ∧ Discovery.FromAnchor (Discovery.annotation (language q) ann) u) := by
  have probe_ := Discovery.Generates.initializer (probes h form term) h.input.inputs ann
  rw [reads (w := w) (path := path) h.input form] at probe_
  exact ⟨probe_,candidate h term,Declarations.annotated note⟩

end ViveProofs.Inference.Bodies.Replacements
