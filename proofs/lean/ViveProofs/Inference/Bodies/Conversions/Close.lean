-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Possibilities
import ViveProofs.Inference.Persistence.Queries

/-! The selected source typings represent the model set
    after applying conversion hints. The final checks
    require a unique permitted demand list and the
    requested result across this selected family. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

open NumericRequirements

def Solved (q : Problem) (value : Assignment → α) (v : α) :=
  ∃ z, solveConstraints q = .ok () z ∧ ∀ σ, Model z.store σ → value σ = v

theorem representation {q : Problem} (h : Valid q.store) (unused : q.needs = {}) (scoped_ : HintsAllocated q)
    (ok : solveConstraints q = .ok () z) : Represents z.store (models q) := by
  have dec := solveConstraints_decides q (represents_model h) scoped_ (unused.symm ▸ normalized_empty)
  rw [ok] at dec
  exact dec.1.represents

private theorem conditions {q : Problem} (h : Valid q.store) (mono : q.binder? = none) (empty_ : q.needs = {})
    (scoped_ : HintsAllocated q) :
    Solved q value ty ↔ ∃ ds, ((∃ σ, models q σ) ∧ ∀ σ, models q σ → value σ = ty ∧ demands σ q.constraints.toList = ds) ∧
      ∀ use ∈ ds, Demand.permitted q.env use := by
  have same := constraints_hinted h mono empty_ scoped_
  constructor
  · rintro ⟨z,ok,all⟩
    have rep := representation h empty_ scoped_ ok
    obtain ⟨sat,ds,valid,chosen⟩ := same.mp ⟨z,ok⟩
    exact ⟨ds,⟨sat,fun σ m => ⟨all σ ((rep.models σ).mpr m),chosen σ m⟩⟩,valid⟩
  · rintro ⟨ds,⟨sat,all⟩,valid⟩
    obtain ⟨z,ok⟩ := same.mpr ⟨sat,ds,valid,fun σ m => (all σ m).2⟩
    have rep := representation h empty_ scoped_ ok
    exact ⟨z,ok,fun σ m => (all σ ((rep.models σ).mp m)).1⟩

theorem read_iff (site v q ty) : Returns (readType site v q) ty ↔ Solved q (· v) ty := by
  constructor
  · rintro ⟨z,ok⟩
    obtain ⟨⟨⟩,u,solve,read⟩ := (Parser.reads_bind ..).mp ok
    exact ⟨u,solve,(Unification.known_iff ..).mp (Persistence.known_value read)⟩
  · rintro ⟨z,solve,chosen⟩
    have ans : (z.store.typeOf v).1 = some ty := (Unification.known_iff ..).mpr chosen
    exact ⟨_,(Parser.reads_bind ..).mpr ⟨(),z,solve,(Persistence.known_reads ..).mpr ⟨ans,rfl⟩⟩⟩

def Principal (input : γ → Prop) (spec : Policy γ β) := PrincipalType input (resolved input spec)

theorem Issued.solved {r : Reading α β} (h : Issued r q ctx spec x z cs hs phase) (init : FreshBody q) :
    Solved z (r.value x) ty ↔ Principal (Inference.Alternatives q ctx) spec q.env ty := by
  have mono : z.binder? = none := h.move.same.binder.trans init.noBinder
  have n : z.needs = {} := h.move.same.needs.trans init.noRequirements
  have valid := h.move.ready.valid
  have raw : z.constraints.toList = cs := by rw [h.move.checks,init.noChecks]; rfl
  have p := h.records.allocated init.noHints h.scoped
  rw [conditions valid mono n p,raw,h.move.env]
  simp only [Principal,PrincipalType,h.principal init.noHints]

theorem Describes.close {op : Solve Var} (s : Describes variableRead q ctx spec (op q)) (init : FreshBody q) :
    Returns ((op >>= readType site) q) ty ↔ Principal (Inference.Alternatives q ctx) spec q.env ty := by
  change Returns (EStateM.bind op (readType site) q) ty ↔ _
  rw [EStateM.bind]
  cases eq : op q with
  | error msg z =>
    rw [eq] at s
    constructor
    · rintro ⟨_,h⟩; cases h
    · rintro ⟨_,⟨⟨_,⟨σ,m,rfl⟩,hs,h,_⟩,_⟩,_⟩
      exact (s σ (ty,hs) _ m h).elim
  | ok i z =>
    rw [eq] at s
    obtain ⟨cs,ds,h⟩ := s
    exact (read_iff site i z ty).trans (h.solved init)

end ViveProofs.Inference.Bodies.Conversions
