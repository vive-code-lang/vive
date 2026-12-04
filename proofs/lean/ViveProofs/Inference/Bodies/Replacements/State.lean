-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Progress

/-! During a scan an assignment satisfying every body's deferred
    equations can be extended across its new cells. Conversely,
    the current body's typing is justified by its own edges and
    the equations in the discovery forest. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Data Snapshot)
open Discovery (width)
open Blocks (Config)

structure Start (allowed : Token → Prop) (q : Data) (σ : Assignment) (w : World) : Prop where
  input : Input allowed q
  satisfies : Satisfied q σ
  places : Places q σ w

structure Entry (allowed : Token → Prop) (q : Data) (σ : Assignment) (w : World) (c : Config) (i : Var) : Prop
    extends Start allowed q σ w where
  env : c.env = q.types
  bound : i < width q
  result : σ i = c.result

theorem Entry.next {q z : Snapshot old} (h : Entry allowed q σ w c i) (g : Progress allowed q z)
    (ext : Extension q z σ τ) (out : Places z τ v) : Entry allowed z τ v c i :=
  ⟨⟨g.input,ext.satisfies,out⟩,h.env.trans g.env.symm,g.extended h.bound,(ext.agreement i h.bound).trans h.result⟩

theorem Entry.inner (h : Entry allowed q σ w c i) : Entry allowed q σ (Blocks.enterScope w) c i :=
  ⟨⟨h.input,h.satisfies,h.places.enclosing⟩,h.env,h.bound,h.result⟩

theorem Entry.deeper (h : Entry allowed q σ w c i) : Entry allowed q σ (Blocks.enterLoop w) c i :=
  ⟨⟨h.input,h.satisfies,h.places.deeper⟩,h.env,h.bound,h.result⟩

structure Trace (allowed : Token → Prop) (q z : Snapshot old) (σ : Assignment) (w : World) (law : Assignment → Prop) : Prop where
  progress : Progress allowed q z
  build : ∃ τ, Extension q z σ τ ∧ Places z τ w
  reflect : ∀ τ, Active z τ → law τ

theorem Trace.refl {q : Snapshot old} (h : Start allowed q σ w) (p : ∀ τ, Active q τ → rule τ) :
    Trace allowed q q σ w rule := ⟨.refl h.input,⟨σ,.refl h.satisfies,h.places⟩,p⟩

theorem Trace.congr (h : Trace allowed q z σ w p) (r : ∀ τ, p τ → t τ) : Trace allowed q z σ w t :=
  ⟨h.progress,h.build,fun τ active => r τ (h.reflect τ active)⟩

theorem Trace.then (h : Trace allowed q z σ w p) (old : Extension q z σ τ) (k : Trace allowed z u τ v t) :
    Trace allowed q u σ v (fun υ => p υ ∧ t υ) := by
  obtain ⟨υ,e,m⟩ := k.build
  exact ⟨h.progress.then k.progress,⟨υ,old.then h.progress.size e,m⟩,fun υ a => ⟨h.reflect υ (k.progress.active a),k.reflect υ a⟩⟩

def property (q z : Data) (w v : World) (c : Config) (i : Var) (P : Config → World → World → List Demand → Prop) :=
  fun τ => ∃ ds, P {c with result := τ i} (view q τ w) (view z τ v) ds

abbrev StepLaw (q z : Data) (w v : World) (c : Config) (i : Var) (st : Stmt) (flag : Bool) :=
  property q z w v c i (fun c w => Blocks.Step c w st flag)

abbrev BlockLaw (q z : Data) (w v : World) (c : Config) (i : Var) (xs : List Stmt) (flag : Bool) :=
  property q z w v c i (fun c w => Blocks.Block c w xs flag)

def Step (allowed : Token → Prop) (st : Stmt) :=
  ∀ {old : PrivateInputs.Agenda} {q : Snapshot old} {w v c i σ ds flag}, Entry allowed q σ w c i →
    Blocks.Step c w st flag v ds →
    let z := (Discovery.next i st q).2
    Trace allowed q z σ v (StepLaw q z w v c i st flag)

def Block (allowed : Token → Prop) (xs : Array Stmt) :=
  ∀ {old : PrivateInputs.Agenda} {q : Snapshot old} {w v c i σ ds flag}, Entry allowed q σ w c i →
    Blocks.Block c w xs.toList flag v ds →
    let z := (PrivateInputs.scan xs i q).2
    Trace allowed q z σ v (BlockLaw q z w v c i xs.toList flag)

end ViveProofs.Inference.Bodies.Replacements
