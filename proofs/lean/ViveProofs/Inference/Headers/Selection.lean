-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Origins

/-! Installation in an initial header frame always succeeds. It
    constrains each unannotated position independently to its
    reported type when that type meets the position's policy.
    This phase alone needs no restrictions on statement syntax. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

open Discovery (OpenSlot Permits Installed Report Obtains)
open PrivateInputs (discover)

theorem raw_none (slot : OpenSlot q i) : raw q.store i = none := by
  obtain ⟨b,open_⟩ := slot
  simpa [raw,cell,b] using open_

theorem Frame.installable (h : Frame q.store) (f : Forest) (ds : Array Decl) :
    ∃ σ, Installed q ds (Report f) σ := by
  let σ i := (raw q.store i).getD ((Discovery.reported f i).getD .rawWord)
  refine ⟨σ,(h.assignments σ).mpr (by intro i t eq; simp [σ,eq]),?_⟩
  intro i t open_ _ report
  change Discovery.reported f i = some t at report
  simp [σ,raw_none open_,report]

theorem Frame.installs (h : Frame q.store) (ds : Array Decl) :
    ∃ s, privateInputs ds q = .ok () {q with store := s} ∧
      Represents s (Installed q ds (Report (discover q ds))) := by
  have result := Discovery.privateInputs_correct h.valid ds
  obtain ⟨z,ok⟩ := result.success_iff.mpr (h.installable ..)
  rw [ok] at result
  exact ⟨z.store,by rw [← result.1,ok],result.2.2⟩

theorem Frame.obtains (h : Frame q.store) (bound : i < q.store.size) : Obtains q ds i ty ↔
    raw q.store i = some ty ∨ (raw q.store i = none ∧ Permits q ds i ty ∧ Report (discover q ds) i ty) := by
  obtain ⟨s,ok,rep⟩ := h.installs ds
  simp only [Obtains,ok,EStateM.Result.ok.injEq,true_and,exists_eq_left',rep.typeOf]
  constructor
  · intro found
    cases e : raw q.store i with
    | some t =>
      obtain ⟨σ,m⟩ := rep.satisfiable
      have actual := (h.assignments σ).mp m.1 i t e
      exact Or.inl (congrArg some (actual.symm.trans (found σ m)))
    | none =>
      have indep := Discovery.independent_of_fixed (raw_open bound e) h.roots
      exact Or.inr ⟨rfl,(Installed.required found rep.satisfiable indep).2⟩
  · rintro (written|⟨open_,eligible,chosen⟩) σ m
    · exact (h.assignments σ).mp m.1 i ty written
    · exact m.2 i ty (raw_open bound open_) eligible chosen

def AnswerWith (s : Schema) (ds : Array Decl) (fixed : Address → Ty → Prop) (addr : Address) (ty : Ty) :=
  slot s.plans addr = some (some ty) ∨ (slot s.plans addr = some none ∧ Allowed s ds addr ty ∧ fixed addr ty)

def readPosition (q : Problem) (addr : Address) :=
  (reference q addr).bind fun i => (q.store.typeOf i).1

def AnswersWith (s : Schema) (ds : Array Decl) (fixed : Address → Ty → Prop) (z : Problem) :=
  ∀ addr ty, readPosition z addr = some ty ↔ AnswerWith s ds fixed addr ty

def Interprets (q : Problem) (ds : Array Decl) (fixed : Address → Ty → Prop) :=
  ∀ ⦃addr i ty⦄, reference q addr = some i → (Report (discover q ds) i ty ↔ fixed addr ty)

theorem Interprets.position (view : Interprets q ds fixed) (catalog : Catalog q) (ref : reference q addr = some i) :
    Obtains q ds i ty ↔ AnswerWith (schema q) ds fixed addr ty := by
  rw [catalog.frame.obtains (catalog.slot_bound ref),view ref]
  have pos : slot (schema q).plans addr = some (raw q.store i) := by simp [schema,slot_reference,ref]
  simp only [AnswerWith,pos,Option.some.injEq]
  cases init : raw q.store i with
  | none => rw [allowed_iff catalog ref init]
  | some _ => simp

theorem Interprets.installed (view : Interprets q ds fixed) (catalog : Catalog q) :
    ∃ s, privateInputs ds q = .ok () {q with store := s} ∧ AnswersWith (schema q) ds fixed {q with store := s} := by
  obtain ⟨s,ok,_⟩ := catalog.frame.installs ds
  refine ⟨s,ok,?_⟩
  intro addr ty
  change (reference q addr).bind (fun i => (s.typeOf i).1) = some ty ↔ _
  cases ref : reference q addr with
  | none => simp [AnswerWith,schema,slot_reference,ref]
  | some _ => rw [←view.position catalog ref]; simp [Obtains,ok]

theorem read_eq (eqv : ∀ a t, readPosition x a = some t ↔ readPosition y a = some t) :
    readPosition x = readPosition y := by
  funext addr
  cases p : readPosition x addr with
  | some t => exact ((eqv addr t).mp p).symm
  | none =>
    cases v : readPosition y addr with
    | none => rfl
    | some t => cases p.symm.trans ((eqv addr t).mpr v)

end ViveProofs.Inference.Headers
