-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Motion.Storage

/-! Transfer the required input and memo equations across a physical
    worker edge. Only cells touched by the statement can invalidate
    an equation. A producer can establish a new fact on its result. -/
namespace ViveProofs.Renderer.Views.Motion
open Vive C.Views C.Views.Motion
open C.Scalar (Expr Place)
open C.Scalar.Motion (Need Memo)
variable {vars : Vars} {s t : Slots} {n d : Need}

open C.Views.Loans (touched)
open Renderer.Motion (Set Stored)

def Stable (vars : Vars) (b : Block) (s t : Slots) :=
  ∀ (i : Nat), ¬touched vars b i → t[i]? = s[i]?

structure Record (vars : Vars) (n : Need) (b : Block) (s t : Slots) : Prop where
  before : Stable vars b s t
  produced : ∀ p, produces vars p b → Set (addr vars) (store vars t) p
  established : ∀ m, creates vars n m b → Stored (addr vars) (store vars t) m

theorem stay (vars : Vars) (block : Block) (s : Slots) : Stable vars block s s := fun _ _ => rfl

theorem Stable.trans (h : Stable vars b s t) (k : Stable vars b t u) : Stable vars b s u :=
  fun i miss => (k i miss).trans (h i miss)

theorem changed {j : Nat} (wrote : touched vars b j) : Stable vars b s (s.set! j v) := by
  intro i miss
  have neq : j ≠ i := by rintro rfl; contradiction
  simp [neq]

theorem retained (ok : Carries vars b n d) (same : Stable vars b s t)
    (produce : ∀ p ∈ d.inputs, produces vars p b → Set (addr vars) (store vars t) p)
    (create : ∀ m ∈ d.saved, creates vars n m b → Stored (addr vars) (store vars t) m)
    (prior : Facts vars n s) :
    Facts vars d t := by
  constructor
  · intro p present_
    rcases ok.1 p present_ with ⟨mem,keep⟩ | made
    · obtain ⟨v,h⟩ := prior.inputs p mem
      exact ⟨v,(agrees (same _ keep)).trans h⟩
    · exact produce p present_ made
  · intro m present_
    rcases ok.2 m present_ with ⟨mem,keep⟩ | made
    · exact Renderer.Motion.kept (fun p h => agrees (same _ (keep p h))) (prior.saved m mem)
    · exact create m present_ made

theorem agreed (ok : Carries vars b n d) (rec : Record vars n b s t) (prior : Facts vars n s) :
    Facts vars d t :=
  retained ok rec.before (fun p _ => rec.produced p) (fun m _ => rec.established m) prior

theorem plain (ok : passive b) (same : Stable vars b s t) : Record vars n b s t := by
  refine ⟨same,?_,?_⟩
  · intro p h
    unfold produces at h
    split at h <;> contradiction
  · intro m h
    unfold creates at h
    split at h <;> contradiction

theorem site {w : Worker} (proof : Valid plan w) (fetch : w.fetch loc = some b) : Rule w.vars plan loc b := by
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp fetch
  exact proof (loc,b) (by rw [eq]; simp)

def Recorded (plan : Plan) (w : Worker) (loc : String) (s : Slots) := Facts w.vars (plan.need loc) s

theorem Recorded.step {w : Worker} (facts : Recorded plan w loc s) (proof : Valid plan w)
    (fetch : w.fetch loc = some b) (edge : target ∈ b.targets) (case_ : phase b = none)
    (obs : Record w.vars (plan.need loc) b s t) : Recorded plan w target t := by
  have holds := site proof fetch
  rw [Rule,case_] at holds
  exact agreed (holds _ edge) obs facts

theorem Recorded.keep {w : Worker} (facts : Recorded plan w loc s) (proof : Valid plan w)
    (fetch : w.fetch loc = some b) (edge : target ∈ b.targets) (ok : passive b) (same : Stable w.vars b s t) :
    Recorded plan w target t :=
  facts.step proof fetch edge (by unfold phase; split <;> first | rfl | contradiction) (plain ok same)

end ViveProofs.Renderer.Views.Motion
