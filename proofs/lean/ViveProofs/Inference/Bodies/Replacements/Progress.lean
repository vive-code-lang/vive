-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Input

/-! Scanning a statement preserves every previously
    supported local equation. A full assignment may be
    extended to newly allocated cells without changing
    its value on any earlier position. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Data Snapshot)
open Discovery (width language)

def Active (q : Snapshot old) := Supported q (current q)

structure Progress (allowed : Conversions.Heads) (q z : Snapshot old) : Prop where
  input : Input allowed z
  language : Discovery.language z = Discovery.language q
  size : width q ≤ width z
  current : Replacements.current z = Replacements.current q
  todo : q.pending.queue.todo ⊆ z.pending.queue.todo
  keeps : ∀ τ, Discovery.fits z τ → Discovery.fits q τ
  holds : ∀ i τ, Holds z i τ → Holds q i τ

theorem Progress.supports (h : Progress allowed q z) (i τ) (m : Supported z i τ) : Supported q i τ :=
  ⟨h.keeps τ m.1,h.holds i τ m.2⟩

theorem Progress.refl {q : Snapshot old} (h : Input allowed q) : Progress allowed q q :=
  ⟨h,rfl,Nat.le_refl _,rfl,fun _ h => h,fun _ h => h,fun _ _ h => h⟩

theorem Progress.then (a : Progress allowed q z) (b : Progress allowed z v) : Progress allowed q v :=
  ⟨b.input,b.language.trans a.language,Nat.le_trans a.size b.size,b.current.trans a.current,
    fun _ h => b.todo (a.todo h),fun τ h => a.keeps τ (b.keeps τ h),fun i τ h => a.holds i τ (b.holds i τ h)⟩

theorem Progress.active (a : Progress allowed q z) (sat : Active z τ) : Active q τ :=
  a.supports _ τ (a.current ▸ sat)

theorem Progress.extended (a : Progress allowed q z) (slot : i < width q) : i < width z :=
  Nat.lt_of_lt_of_le slot a.size

theorem Progress.table (a : Progress allowed q z) : z.signatures = q.signatures := signature_set a.language
theorem Progress.env (a : Progress allowed q z) : z.types = q.types := congrArg (fun l => l.calls.env) a.language

theorem Progress.same (a : Progress allowed q z) (h : z.locals = q.locals) : view z = view q :=
  Replacements.same a.language h

theorem Input.grow {q z : Snapshot old} (h : Input allowed q) (k : Discovery.Growth q z)
    (bindings : Discovery.Locals z) : Progress allowed q z := by
  have edges_ (i) : Replacements.edges z i = Replacements.edges q i := by simp [Replacements.edges,k.replacements]
  have bounds : BoundedEdges z := by
    intro i pair mem
    rw [edges_] at mem
    obtain ⟨l,r⟩ := h.edges i pair mem
    exact ⟨Nat.lt_of_lt_of_le l k.size,Nat.lt_of_lt_of_le r k.size⟩
  have names : Discovery.Headers (width z) (language z) := k.language.symm ▸ h.headers.grow k.size
  have hd : ∀ n, allowed.allowed n → Selected (language z) allowed n := k.language.symm ▸ h.heads
  refine ⟨⟨k.bounded,names,bindings,bounds,hd⟩,k.language,k.size,k.tracking.current,k.todo,k.retains,?_⟩
  intro i τ m
  simpa only [Holds,edges_] using m

theorem Input.after {q z : Snapshot old} (h : Input allowed q) (k : Discovery.Growth q z) (vars : z.locals = q.locals) :
    Progress allowed q z := h.grow k ((h.inputs.after k vars).locals)

structure Extension (q z : Data) (σ τ : Assignment) : Prop where
  satisfies : Satisfied z τ
  agreement : AgreesOn (width q) σ τ

theorem Extension.refl (h : Satisfied q σ) : Extension q q σ σ := ⟨h,AgreesOn.refl _ _⟩

theorem Extension.then (h : Extension q z σ τ) (b : width q ≤ width z) (k : Extension z v τ υ) :
    Extension q v σ υ := ⟨k.satisfies,h.agreement.then b k.agreement⟩

theorem Extension.after {q z : Snapshot old} (g : Discovery.Growth q z) (bounds : BoundedEdges q)
    (begin_ : Satisfied q σ) (fit : Discovery.fits z τ) (move : AgreesOn (width q) σ τ) : Extension q z σ τ := by
  refine ⟨⟨fit,?_⟩,move⟩
  intro i
  have eq : Replacements.edges z i = Replacements.edges q i := by simp [Replacements.edges,g.replacements]
  unfold Holds
  rw [eq]
  exact (begin_.2 i).extend bounds move

theorem Extension.places (h : Extension q z σ τ) (info : Input allowed q) (kept : view z = view q)
    (previous : Places q σ w) : Places z τ w := by
  unfold Places
  rw [kept]
  exact (info.captures σ τ h.agreement).trans previous

end ViveProofs.Inference.Bodies.Replacements
